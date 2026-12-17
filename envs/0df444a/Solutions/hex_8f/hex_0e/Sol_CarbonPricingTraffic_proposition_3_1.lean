-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:37:07.001105+00:00
-- url     : https://prove2.me/submissions/4a53d4a7-e4b6-4ad8-a55a-0e9f94ac1113

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness


namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

open CarbonPricingTraffic CarbonPricingTraffic.Aux in
theorem solution (C : FunctionClass) (hC : IsContinuousClass C) :
    priceOfStability C ≤ implementabilityFactor C := by
  classical
  refine le_iInf fun α => le_iInf fun hα => le_iInf fun hscale => ?_
  refine iSup_le fun N => iSup_le fun τ => iSup_le fun hτC => ?_
  obtain ⟨hτc, hτ0⟩ := hC N τ hτC
  set T : N.Flow → ℝ := fun x => totalTravel τ x with hT
  have hTc : ContinuousOn T N.feasible :=
    continuousOn_finsetSum _ fun ip _ =>
      ((continuous_apply ip).comp_continuousOn hτc).mul (continuous_apply ip).continuousOn
  have hT0 : ∀ x ∈ N.feasible, 0 ≤ T x := fun x hx =>
    Finset.sum_nonneg fun ip _ => mul_nonneg (hτ0 x hx ip) (hx.1 ip)
  obtain ⟨y, hy, hymin⟩ := (feasible_compact N).exists_isMinOn (feasible_nonempty N) hTc
  set OPT := T y with hOPT
  have hOPT0 : 0 ≤ OPT := hT0 y hy
  have hden : (⨅ (x : N.Flow) (_ : x ∈ N.feasible), ENNReal.ofReal (totalTravel τ x)) =
      ENNReal.ofReal OPT := by
    refine le_antisymm (iInf₂_le y hy) (le_iInf₂ fun x hx => ENNReal.ofReal_le_ofReal (hymin hx))
  set Num := ⨅ (x : N.Flow) (_ : N.IsWardrop τ x), ENNReal.ofReal (totalTravel τ x) with hNum
  -- for every δ > 0 the budget `OPT + δ` is strictly feasible for the externality `g = τ`
  have hδ : ∀ δ : ℝ, 0 < δ → Num ≤ ENNReal.ofReal (α * (OPT + δ)) := by
    intro δ hδ
    have hSF : N.StrictlyFeasible (fun (_ : Unit) => τ) (fun _ => OPT + δ) :=
      ⟨fun _ => by linarith, y, hy, fun _ => by
        show ∑ ip, τ y ip * y ip < OPT + δ
        have : T y = OPT := rfl
        simp only [hT, totalTravel] at this; linarith⟩
    obtain ⟨-, x, ⟨price, hp0, hWE⟩, hresp⟩ :=
      hscale N Unit τ (fun _ => τ) hτc (fun _ => hτC) (fun _ => OPT + δ) hSF
    have hW : N.IsWardrop τ x := by
      refine ⟨hWE.1, fun i p q hpos => ?_⟩
      have h := hWE.2 i p q hpos
      simp only [Inst.pricedCost, Finset.univ_unique, Finset.sum_singleton] at h
      have h1 : 0 < 1 + price default := by linarith [hp0 default]
      have e1 : τ x ⟨i, p⟩ + price default * τ x ⟨i, p⟩ = (1 + price default) * τ x ⟨i, p⟩ := by ring
      have e2 : τ x ⟨i, q⟩ + price default * τ x ⟨i, q⟩ = (1 + price default) * τ x ⟨i, q⟩ := by ring
      rw [e1, e2] at h
      exact le_of_mul_le_mul_left h h1
    have hTx : totalTravel τ x ≤ α * (OPT + δ) := by
      have := hresp ()
      simpa [Inst.totalExt, totalTravel] using this
    exact (iInf₂_le x hW).trans (ENNReal.ofReal_le_ofReal hTx)
  have hNumle : Num ≤ ENNReal.ofReal α * ENNReal.ofReal OPT := by
    rw [← ENNReal.ofReal_mul hα]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    set δ : ℝ := ε / (α + 1) with hδdef
    have hδ0 : 0 < δ := div_pos hε' (by linarith)
    refine (hδ δ hδ0).trans ?_
    have hαδ : α * δ ≤ ε := by
      rw [hδdef, mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    calc ENNReal.ofReal (α * (OPT + δ)) = ENNReal.ofReal (α * OPT + α * δ) := by ring_nf
      _ ≤ ENNReal.ofReal (α * OPT) + ENNReal.ofReal (α * δ) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal (α * OPT) + ε := by
          gcongr
          calc ENNReal.ofReal (α * δ) ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hαδ
            _ = ε := ENNReal.ofReal_coe_nnreal
  rw [hden]
  exact ENNReal.div_le_of_le_mul hNumle
