-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_multi_emission_jacobian_nsd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:13:37.776198+00:00
-- url     : https://prove2.me/submissions/05a70030-8626-4ddb-add6-888e30191e9c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_de.hex_f5.Thm_CarbonPricingTraffic_lemma_4_1_multi

open Filter Topology in
open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (xf : (J → ℝ) → N.Flow)
    (hxf : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xf l ∈ N.WE τ (Inst.constExt g0) l)
    (l : J → ℝ) (hl : ∀ j, 0 < l j) (M : (J → ℝ) →L[ℝ] (J → ℝ))
    (hM : HasFDerivAt (fun μ j => Inst.totalExt (Inst.constExt g0) j (xf μ)) M l) :
    (∀ h : J → ℝ, ∑ j, h j * M h j ≤ 0) ∧ ∀ j, M (Pi.single j 1) j ≤ 0 := by
  set Gf : (J → ℝ) → J → ℝ := fun μ j => Inst.totalExt (Inst.constExt g0) j (xf μ) with hGf
  have key : ∀ h : J → ℝ, ∑ j, h j * M h j ≤ 0 := by
    intro h
    set φ : ℝ → J → ℝ := fun t => Gf (l + t • h) with hφ
    have hline : HasDerivAt (fun t : ℝ => l + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add l
    have hφd : HasDerivAt φ (M h) 0 := by
      have hM' : HasFDerivAt Gf M (l + (0 : ℝ) • h) := by simpa using hM
      exact hM'.comp_hasDerivAt (0 : ℝ) hline
    have hslope := hφd.tendsto_slope_zero_right
    have hlin : Continuous fun w : J → ℝ => ∑ j, h j * w j :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have hlim := (hlin.tendsto (M h)).comp hslope
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, 0 ≤ (l + t • h) j := by
      apply eventually_nhdsWithin_of_eventually_nhds
      rw [Filter.eventually_all]
      intro j
      have hc : Continuous fun t : ℝ => l j + t * h j := by fun_prop
      have h0 : (0 : ℝ) < l j + 0 * h j := by simp [hl j]
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h0)] with t ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    refine le_of_tendsto hlim ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    have htp : (0 : ℝ) < t := htpos
    obtain ⟨hmono, -⟩ := lemma_4_1_multi N τ Φ hΦ g0 l (l + t • h) (fun j => (hl j).le) ht
      (xf l) (xf (l + t • h)) (hxf l fun j => (hl j).le) (hxf _ ht)
    simp only [Function.comp, φ, zero_add, zero_smul, add_zero, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Gf]
    have e : ∀ j, ((l + t • h) j - l j) = t * h j := by
      intro j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [e] at hmono
    have e2 : ∑ j, h j * (t⁻¹ * (Inst.totalExt (Inst.constExt g0) j (xf (l + t • h)) -
        Inst.totalExt (Inst.constExt g0) j (xf l))) =
        t⁻¹ * ∑ j, t * h j * (Inst.totalExt (Inst.constExt g0) j (xf (l + t • h)) -
        Inst.totalExt (Inst.constExt g0) j (xf l)) * t⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    have e3 : ∑ j, t * h j * (Inst.totalExt (Inst.constExt g0) j (xf (l + t • h)) -
        Inst.totalExt (Inst.constExt g0) j (xf l)) * t⁻¹ =
        (∑ j, t * h j * (Inst.totalExt (Inst.constExt g0) j (xf (l + t • h)) -
        Inst.totalExt (Inst.constExt g0) j (xf l))) * t⁻¹ := by
      rw [Finset.sum_mul]
    rw [e2, e3]
    have hti : 0 < t⁻¹ := inv_pos.mpr htp
    have := mul_nonpos_of_nonpos_of_nonneg hmono hti.le
    exact mul_nonpos_of_nonneg_of_nonpos hti.le this
  refine ⟨key, fun j => ?_⟩
  have := key (Pi.single j 1)
  simpa [Pi.single_apply] using this
