-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_posDef_gram_14724f82f339
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:52:09.367225+00:00
-- url     : https://prove2.me/submissions/305fffc4-f359-4a4d-bad9-84c216a01a94

import Mathlib
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Theorems.hex_ef.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integrable_gram_d87153b07a74
import Theorems.hex_3a.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_mem_mcPts_of_pts_ab323bd0df5f
import Theorems.hex_ce.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_exists_form_J_56c8d6ff486e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c4.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_resPt_584ad6e85ad5
import Theorems.hex_00.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_dV_pos_of_isOpen_5a5150769ec5
import Theorems.hex_b6.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integral_symMeasure_c44f516c8d92
import Theorems.hex_4e.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_resPt_mem_pts_b99301076792
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_ee.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_map_intQ
import Theorems.hex_48.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_coeff_eq_zero_of_vanish
import Theorems.hex_3a.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_continuousOn_normSq
import Theorems.hex_c6.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isDegZero_normSq
import Theorems.hex_b7.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_linIndep_rat_of_isSecBasis
import Theorems.hex_7f.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sum_secFun_smul
import Theorems.hex_6d.hex_46.Thm_ReciprocityTheory_GeometryOfNumbersTheory_bGram_isHermitian
import Theorems.hex_15.hex_f8.Thm_ReciprocityTheory_GeometryOfNumbersTheory_dot_bGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.AnForm.M
open scoped ENNReal ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
theorem _root_.solution (d : HSMDatum D Ω κ) {n r : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ}
    (hb : IsSecBasis d.x n b) : (bGram (symMeasure d) (fun k => secFun (b k)) (wgt d.m n)).PosDef := by
  classical
  have hint := integrable_gram d hb.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (bGram_isHermitian _ _ _) fun c hc => ?_
  rw [dot_bGram _ _ _ hint c, Complex.zero_lt_real]
  set h : (Ix κ → ℂ) → ℝ := fun z => ‖∑ i, c i * secFun (b i) z‖ ^ 2 * wgt d.m n z with hh
  have hnn : ∀ z, 0 ≤ h z := fun z =>
    mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg (d.m.nonneg z) _))
  have hcont : ContinuousOn h {0}ᶜ := continuousOn_normSq d.smooth b c
  have hdeg : ∀ (a : ℂ) z, a ≠ 0 → h (a • z) = h z := fun a z ha => isDegZero_normSq hb.1 c a z ha
  change 0 < ∫ z, h z ∂(symMeasure d)
  rw [integral_symMeasure d hcont hdeg, smul_eq_mul]
  have hA : 0 ≤ ∫ y, h (resPt d y) ∂d.dV := integral_nonneg fun y => hnn _
  have hB : 0 ≤ ∫ y, h (conjPt (resPt d y)) ∂d.dV := integral_nonneg fun y => hnn _
  by_contra hle
  have hA0 : ∫ y, h (resPt d y) ∂d.dV = 0 := by
    push Not at hle
    nlinarith

  have := d.vol.1
  have hc1 := continuous_degZero_resPt d hcont hdeg
  have hi1 : Integrable (fun y => h (resPt d y)) d.dV :=
    integrableOn_univ.1 (hc1.continuousOn.integrableOn_compact isCompact_univ)
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => hnn _) hi1).mp hA0
  have hv : ∀ y, h (resPt d y) = 0 := by
    intro y₀
    by_contra hy₀
    have hO : IsOpen {y | h (resPt d y) ≠ 0} := isOpen_ne_fun hc1 continuous_const
    have hpos := dV_pos_of_isOpen d hO ⟨y₀, hy₀⟩
    exact hpos.ne' (ae_iff.mp hae)
  set F : (Ix κ → ℂ) → ℂ := fun z => ∑ i, c i * secFun (b i) z with hF
  have hFv : ∀ y, F (resPt d y) = 0 := by
    intro y
    have h1 := hv y
    have hw : 0 < wgt d.m n (resPt d y) := inv_pos.mpr (pow_pos (d.m.pos _ (resPt_mem_pts d y).1) _)
    have h2 : ‖F (resPt d y)‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h' | h'
      · exact h'
      · exact absurd h' hw.ne'
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

  have hFpts : ∀ z ∈ pts (coordIdeal ℤ d.x), z ∉ mcPts (ι := GlobalTheory κ) d.J → F z = 0 := by
    intro z hz hzJ
    obtain ⟨y, hy⟩ := d.R.surj z (mem_mcPts_of_pts hz) hzJ
    obtain ⟨a, ha, he⟩ := sameOrbit_eq_smul hy
    have h1 : ∑ i, c i * secFun (b i) (a • z) = 0 := by
      have := hFv y
      change ∑ i, c i * secFun (b i) (d.R.lift y y) = 0 at this
      rwa [he] at this
    rw [sum_secFun_smul hb.1 c a z] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ha)
  have hX : Nonempty d.R.X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 : d.dV Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨y₀⟩ := hX
  have hF0 : F 0 = 0 := by
    have h1 := sum_secFun_smul hb.1 c 0 (resPt d y₀)
    rw [zero_smul] at h1
    change F 0 = _ at h1
    have h2 := hFv y₀
    change ∑ i, c i * secFun (b i) (resPt d y₀) = 0 at h2
    rw [h1, h2, mul_zero]

  obtain ⟨g, N, hgJ, -, hgx⟩ := exists_form_J d
  set b' : Fin r → MvPolynomial (Ix κ) ℚ := fun k => b k * map (Int.castRingHom ℚ) g with hb'
  have hli : LinearIndependent ℚ fun k => aeval d.x (b' k) := by
    have hs := linIndep_rat_of_isSecBasis hb
    rw [linearIndependent_iff'] at hs ⊢
    intro s w hsum i hi
    refine hs s w ?_ i hi
    have h1 : (∑ i ∈ s, w i • aeval d.x (b i)) * aeval d.x g = 0 := by
      rw [Finset.sum_mul, ← hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc]
      simp only [hb', map_mul, aeval_map_intQ]
    exact (mul_eq_zero.mp h1).resolve_right hgx
  refine hc (coeff_eq_zero_of_vanish hli fun z hz => ?_)
  have hsum : ∑ k, c k * secFun (b' k) z = F z * eval z (map (Int.castRingHom ℂ) g) := by
    rw [hF, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hb', secFun, map_mul]
    rw [show (map (algebraMap ℚ ℂ)) ((map (Int.castRingHom ℚ)) g) = map (Int.castRingHom ℂ) g by
      rw [MvPolynomial.map_map]; congr 1; try exact RingHom.ext_int _ _]
    try ring
  rw [hsum]
  by_cases hz0 : z = 0
  · rw [hz0, hF0, zero_mul]
  · have hzp : z ∈ pts (coordIdeal ℤ d.x) := ⟨hz0, hz⟩
    by_cases hzJ : z ∈ mcPts (ι := GlobalTheory κ) d.J
    · rw [hzJ.2 g hgJ, mul_zero]
    · rw [hFpts z hzp hzJ, zero_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
