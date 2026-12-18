-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_potential_value_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:01:07.09468+00:00
-- url     : https://prove2.me/submissions/ea05ff21-ec54-4856-9e1d-710f7a90fbfe

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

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

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le


/-- `Φ + t Ψ` is a convex potential of `τ + t g` for `t ≥ 0`. -/
theorem pot_add (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * Ψ x)
      (Inst.pricedCost τ (fun (_ : Unit) => g) (fun _ => t)) := by
  obtain ⟨⟨hdΦ, hgΦ⟩, hcΦ⟩ := hΦ
  obtain ⟨⟨hdΨ, hgΨ⟩, hcΨ⟩ := hΨ
  refine ⟨⟨hdΦ.add (hdΨ.const_mul t), fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * Ψ x)
        (fderivWithin ℝ Φ (Ici 0) x + t • fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
      (hdΦ x hx0).hasFDerivWithinAt.add ((hdΨ x hx0).hasFDerivWithinAt.const_mul t)
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hgΦ x hx a, hgΨ x hx a, smul_eq_mul]
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton]
  · exact hcΦ.add (hcΨ.smul ht)

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) :
    let v : ℝ → ℝ := fun t => sInf ((fun y => Φ y + t * Ψ y) '' N.feasible)
    ConcaveOn ℝ (Set.Ici 0) v ∧
      (∀ t, 0 ≤ t → ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
        v t = Φ x + t * Ψ x ∧ ∀ μ, 0 ≤ μ → v μ ≤ v t + (μ - t) * Ψ x) ∧
      ∀ t, 0 < t → ∀ D, HasDerivAt v D t →
        ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x = D := by
  intro v
  have hFne : N.feasible.Nonempty := CarbonPricingTraffic.Aux.feasible_nonempty N
  have hsub : N.feasible ⊆ Set.Ici (0 : N.Flow) := fun y hy => (fun ip => hy.1 ip : (0 : N.Flow) ≤ y)
  have hΦc : ContinuousOn Φ N.feasible := hΦ.1.1.continuousOn.mono hsub
  have hΨc : ContinuousOn Ψ N.feasible := hΨ.1.1.continuousOn.mono hsub
  have hbdd : ∀ t : ℝ, BddBelow ((fun y => Φ y + t * Ψ y) '' N.feasible) := fun t =>
    (CarbonPricingTraffic.Aux.feasible_compact N).bddBelow_image
      (hΦc.add (continuousOn_const.mul hΨc))
  have hle : ∀ t, ∀ y ∈ N.feasible, v t ≤ Φ y + t * Ψ y := fun t y hy =>
    csInf_le (hbdd t) ⟨y, hy, rfl⟩
  have hge : ∀ t c, (∀ y ∈ N.feasible, c ≤ Φ y + t * Ψ y) → c ≤ v t := by
    intro t c hc
    exact le_csInf (hFne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)
  have hsup : ∀ t, 0 ≤ t → ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      v t = Φ x + t * Ψ x ∧ ∀ μ, 0 ≤ μ → v μ ≤ v t + (μ - t) * Ψ x := by
    intro t ht x hx
    have hmin := ((proposition_4_1 N _ _ (pot_add N τ Φ hΦ g Ψ hΨ t ht)).1 x hx.1).1 hx
    have hvt : v t = Φ x + t * Ψ x := le_antisymm (hle t x hx.1) (hge t _ hmin)
    refine ⟨hvt, fun μ _ => ?_⟩
    have := hle μ x hx.1
    rw [hvt]; linarith
  refine ⟨⟨convex_Ici 0, fun a _ b _ p q hp hq hpq => ?_⟩, hsup, ?_⟩
  · refine hge _ _ fun y hy => ?_
    have h1 := hle a y hy
    have h2 := hle b y hy
    simp only [smul_eq_mul]
    have e : Φ y + (p * a + q * b) * Ψ y =
        p * (Φ y + a * Ψ y) + q * (Φ y + b * Ψ y) := by
      have hq' : q = 1 - p := by linarith
      subst hq'; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hq]
  · intro t ht D hD x hx
    obtain ⟨hvt, hsg⟩ := hsup t ht.le x hx
    set φ : ℝ → ℝ := fun μ => v t + (μ - t) * Ψ x - v μ with hφ
    have hmin : IsLocalMin φ t := by
      filter_upwards [Ioi_mem_nhds ht] with μ hμ
      have := hsg μ (le_of_lt hμ)
      simp only [hφ, sub_self, zero_mul, add_zero]
      linarith
    have hφd : HasDerivAt φ (Ψ x - D) t := by
      have h1 : HasDerivAt (fun μ : ℝ => (μ - t) * Ψ x) (Ψ x) t := by
        simpa using ((hasDerivAt_id t).sub_const t).mul_const (Ψ x)
      exact ((h1.const_add (v t)).sub hD)
    have := hmin.hasDerivAt_eq_zero hφd
    linarith
