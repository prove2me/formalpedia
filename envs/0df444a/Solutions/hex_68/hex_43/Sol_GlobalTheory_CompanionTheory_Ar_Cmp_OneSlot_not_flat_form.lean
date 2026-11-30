-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot.not_flat_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:30:54.825179+00:00
-- url     : https://prove2.me/submissions/5830303f-0ecf-48e7-ac44-45dcaefd0431

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioSameDivisorMultiplicitiesStatement
import Definitions.hex_ec.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormula
import Theorems.hex_11.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneSlot_mem_mcPts_span
import Theorems.hex_f1.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_segre_lift
import Theorems.hex_ce.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brBad_null
import Theorems.hex_1b.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brGood
import Theorems.hex_f5.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brW_mem_fibre
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit
import Theorems.hex_fd.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_projB_null
import Theorems.hex_9c.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_projection_zero_ne_of_notMem_bridgeBadSet
import Theorems.hex_28.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_Geo_psi_lift_eq
import Theorems.hex_08.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sameOrbit_of_segre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
open MvPolynomial MeasureTheory Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P J : Ideal (MRing ι)} {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
theorem _root_.solution (R : AnLogRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) {s : MRing ι} {a : K → ℕ}
    (hs : IsMultiHomog s a) (hsP : s ∉ P) (j : Fin R.A.n) {O : Set (Fin e → ℂ)}
    (hO : IsOpen O) (hOt : O ⊆ (R.A.chart j).target) (hne : O.Nonempty)
    (h0 : ∀ u ∈ O, evC (R.lift ((R.A.chart j).symm u) ((R.A.chart j).symm u)) s = 0) : False := by
  have hJh : IsMultiHomogIdeal (Ideal.span {s}) :=
    ⟨{s}, fun f hf => ⟨a, by rw [mem_singleton_iff.mp hf]; exact hs⟩, rfl⟩
  have hJP : ¬ Ideal.span {s} ≤ P := fun h => hsP ((Ideal.span_singleton_le_iff_mem _).mp h)
  have hN := projB_null Ψ hP hΨ hJh hJP

  obtain ⟨u1, hu1O, hu1⟩ : ∃ u ∈ O, (R.A.chart j).symm u ∉ brBad R Ψ := by
    by_contra hall
    push Not at hall
    obtain ⟨u, hu⟩ := hne
    have hpos := IsOpen.measure_pos volume hO ⟨u, hu⟩
    have hsub : O ⊆ (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' brBad R Ψ :=
      fun v hv => ⟨hOt hv, hall v hv⟩
    exact hpos.ne' (measure_mono_null hsub (brBad_null R Ψ hP hΨ j))
  have hu1t := hOt hu1O
  set x1 := (R.A.chart j).symm u1 with hx1
  have hchart : R.A.chart j x1 = u1 := (R.A.chart j).right_inv hu1t
  obtain ⟨hQa, hQd⟩ := brGood R Ψ x1 hu1 j ((R.A.chart j).map_target hu1t)
  rw [hchart] at hQa hQd
  set Q := brQ R Ψ ∘ (R.A.chart j).symm with hQ
  have hsurj : LinearMap.range (fderiv ℂ Q u1 : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) = ⊤ := by
    have hu : IsUnit (fderiv ℂ Q u1 : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hQd)
    exact LinearMap.range_eq_top.mpr ((Module.End.isUnit_iff _).mp hu).2
  have hmap : map Q (𝓝 u1) = 𝓝 (Q u1) := hQa.hasStrictFDerivAt.map_nhds_eq_of_surj hsurj

  have hV : (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U x1 ∈ 𝓝 u1 :=
    ((R.A.chart j).isOpen_inter_preimage_symm (R.isOpen_U x1)).mem_nhds ⟨hu1t, R.mem_U x1⟩
  have hG : ContinuousAt (fun u => Ψ (segre (R.lift x1 ((R.A.chart j).symm u))) 0) u1 :=
    (analyticAt_pi_iff.mp (analyticAt_segre_lift R Ψ x1 j ⟨hu1t, R.mem_U x1⟩) 0).continuousAt
  have hG0 : Ψ (segre (R.lift x1 x1)) 0 ≠ 0 := projection_zero_ne_of_notMem_bridgeBadSet R Ψ hu1
  have hev : ∀ᶠ u in 𝓝 u1, Q u ∈ {y : Fin e → ℂ | ∃ z ∈ mcPts P, z ∈ mcPts (Ideal.span {s}) ∧
      Ψ (segre z) = Fin.cons 1 y} := by
    filter_upwards [hV, hG.eventually_ne hG0, hO.mem_nhds hu1O] with u huV hune huO
    set x := (R.A.chart j).symm u with hx
    have hx0 : Ψ (segre (R.lift x x)) 0 ≠ 0 := by
      obtain ⟨μ, hμ, hμeq⟩ := psi_lift_eq R huV.2 Ψ
      rw [hμeq, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hμ hune
    obtain ⟨z, hz, hzw, hzΨ⟩ := brW_mem_fibre R Ψ hP.1 hP.2.1.2.1 hx0
    refine ⟨z, hz, ?_, ?_⟩
    · have hmem := R.mem x x (R.mem_U x)
      have hl : R.lift x x ∈ mcPts (Ideal.span {s}) := mem_mcPts_span hmem.1 (h0 u huO)
      refine mem_mcPts_of_sameOrbit hJh (sameOrbit_of_segre hmem.1 (Ψ (segre (R.lift x x)) 0)⁻¹
        (inv_ne_zero hx0) hzw) hl
    · rw [hzw]
      exact hzΨ
  have hmem : {y : Fin e → ℂ | ∃ z ∈ mcPts P, z ∈ mcPts (Ideal.span {s}) ∧
      Ψ (segre z) = Fin.cons 1 y} ∈ 𝓝 (Q u1) := by
    rw [← hmap]
    exact hev
  exact (Measure.measure_pos_of_mem_nhds volume hmem).ne' hN
end GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
