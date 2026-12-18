-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_prices_compact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:01:38.642701+00:00
-- url     : https://prove2.me/submissions/fbb7a6a4-e260-467e-b4e0-eb8bb686f4a3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_34.hex_08.Thm_CarbonPricingTraffic_section_3_1_wardrop_closed_graph
import Theorems.hex_90.hex_cd.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_multi
import Theorems.hex_85.hex_a9.Thm_CarbonPricingTraffic_section_5_3_market_price_bound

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

open CarbonPricingTraffic CarbonPricingTraffic.Inst CarbonPricingTraffic.Aux in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (Inst.constExt g0) B y) :
    {price : J → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0}.Nonempty ∧
      IsCompact {price : J → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0} := by
  classical
  set M := {price : J → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0} with hMdef
  refine ⟨section_5_3_market_equilibrium_multi N τ hτ g0 B hB, ?_⟩
  obtain ⟨y, hyF, hyB⟩ := hB
  set G : J → N.Flow → ℝ := fun j w => Inst.totalExt (Inst.constExt g0) j w with hGdef
  have hgap_cont : ContinuousOn (fun x => ∑ ip, τ x ip * (y ip - x ip)) N.feasible :=
    continuousOn_finsetSum _ fun ip _ =>
      ((continuous_apply ip).comp_continuousOn hτ).mul
        (continuousOn_const.sub (continuous_apply ip).continuousOn)
  set D := sSup ((fun x => ∑ ip, τ x ip * (y ip - x ip)) '' N.feasible) with hDdef
  have hD : ∀ x ∈ N.feasible, ∑ ip, τ x ip * (y ip - x ip) ≤ D := fun x hx =>
    le_csSup ((feasible_compact N).image_of_continuousOn hgap_cont).bddAbove ⟨x, hx, rfl⟩
  have hδ : ∀ j, 0 < B j - G j y := fun j => sub_pos.2 (hyB j)
  have hsub : M ⊆ Set.pi Set.univ (fun j => Set.Icc (0 : ℝ) (D / (B j - G j y))) := by
    rintro p ⟨hp0, x, hxW, hxB, hxs⟩ j -
    refine ⟨hp0 j, ?_⟩
    have h := (section_5_3_market_price_bound N τ g0 B p hp0 x hxW hxs y hyF).2 hyB j
    rw [le_div_iff₀ (hδ j)]
    linarith [hD x hxW.1]
  have hclosed : IsClosed M := by
    refine IsSeqClosed.isClosed fun {ps} {p₀} hmem hlim => ?_
    choose hnn xs hxW hxB hxc using hmem
    have hxF : ∀ n, xs n ∈ N.feasible := fun n => (hxW n).1
    obtain ⟨x₀, hx₀F, φ, hφ, hconv⟩ := (feasible_compact N).tendsto_subseq hxF
    have hlimφ : Filter.Tendsto (ps ∘ φ) Filter.atTop (nhds p₀) := hlim.comp hφ.tendsto_atTop
    have hW0 : x₀ ∈ N.WE τ (Inst.constExt g0) p₀ :=
      section_3_1_wardrop_closed_graph N τ hτ (Inst.constExt g0) (fun _ => continuousOn_const)
        (ps ∘ φ) (xs ∘ φ) p₀ x₀ hlimφ hconv (fun n => hxW (φ n))
    have hG : ∀ j, Filter.Tendsto (fun n => G j (xs (φ n))) Filter.atTop (nhds (G j x₀)) := by
      intro j
      have hc : Continuous (fun w : N.Flow => G j w) := by
        simp only [hGdef, Inst.totalExt, Inst.constExt]
        exact continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)
      exact (hc.tendsto x₀).comp hconv
    have hpj : ∀ j, Filter.Tendsto (fun n => ps (φ n) j) Filter.atTop (nhds (p₀ j)) := fun j =>
      (continuous_apply j).continuousAt.tendsto.comp hlimφ
    refine ⟨fun j => ge_of_tendsto' (hpj j) fun n => hnn (φ n) j, x₀, hW0,
      fun j => le_of_tendsto' (hG j) fun n => hxB (φ n) j, fun j => ?_⟩
    have hprod : Filter.Tendsto (fun n => ps (φ n) j * (G j (xs (φ n)) - B j)) Filter.atTop
        (nhds (p₀ j * (G j x₀ - B j))) := (hpj j).mul ((hG j).sub tendsto_const_nhds)
    exact tendsto_nhds_unique hprod (tendsto_const_nhds.congr fun n => (hxc (φ n) j).symm)
  exact (isCompact_univ_pi fun j => isCompact_Icc).of_isClosed_subset hclosed hsub
