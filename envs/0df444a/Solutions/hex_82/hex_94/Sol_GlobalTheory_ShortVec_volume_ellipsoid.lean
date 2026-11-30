-- Prove2me | solution 1 for GlobalTheory.ShortVec.volume_ellipsoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:48.766946+00:00
-- url     : https://prove2.me/submissions/891f67f6-d84c-4857-846f-51d3ea2a5c9f

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_47.hex_d3.Def_ReciprocityTheory_SemistableReduction_SemiDegC
import Definitions.hex_ab.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.ShortVec
namespace GlobalTheory.ShortVec
theorem _root_.solution {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.PosDef) {R : ℝ} (hR : 0 < R) :
    (volume {y : Fin 2 → ℂ | ReciprocityTheory.GeometryOfNumbersTheory.qC G y ≤ R ^ 2}).toReal =
      Real.pi ^ 2 / 2 * (R ^ 2) ^ 2 / G.det.re := by
  have hH := hG.isHermitian
  have h00 : 0 < G 0 0 := hG.diag_pos
  have h11 : 0 < G 1 1 := hG.diag_pos
  have hdet : 0 < G.det := hG.det_pos
  set a := (G 0 0).re with ha
  set d := (G 1 1).re with hd
  set Δ := G.det.re with hΔ
  set b := G 0 1 with hb
  have ha0 : 0 < a := (Complex.lt_def.1 h00).1
  have hΔ0 : 0 < Δ := (Complex.lt_def.1 hdet).1
  have hG00 : G 0 0 = (a : ℂ) := by
    have := (Complex.lt_def.1 h00).2
    apply Complex.ext <;> simp at this ⊢ <;> linarith
  have hG11 : G 1 1 = (d : ℂ) := by
    have := (Complex.lt_def.1 h11).2
    apply Complex.ext <;> simp at this ⊢ <;> linarith
  have hdC : G.det = (Δ : ℂ) := by
    have := (Complex.lt_def.1 hdet).2
    apply Complex.ext <;> simp at this ⊢ <;> linarith
  have hG10 : G 1 0 = starRingEnd ℂ b := (hH.apply 1 0).symm
  have hΔe : (Δ : ℂ) = a * d - b * starRingEnd ℂ b := by
    rw [← hdC, Matrix.det_fin_two, hG00, hG11, hG10]
  set s := Real.sqrt a with hsdef
  set t := Real.sqrt (Δ / a) with htdef
  have hs0 : 0 < s := Real.sqrt_pos.2 ha0
  have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hΔ0 ha0)
  have hs2 : (s : ℂ) ^ 2 = a := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha0.le]
  have ht2 : (t : ℂ) ^ 2 = Δ / a := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_pos hΔ0 ha0).le, Complex.ofReal_div]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have hsinv : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsC
  have haa : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ haC
  have hsa : ((s : ℂ)⁻¹) ^ 2 = (a : ℂ)⁻¹ := by rw [inv_pow, hs2]
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(s : ℂ), b / s; 0, (t : ℂ)]
  have e1 : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
    rw [Complex.sq_norm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have key : ∀ y : Fin 2 → ℂ, ReciprocityTheory.GeometryOfNumbersTheory.qC G y = ‖(M *ᵥ y) 0‖ ^ 2 + ‖(M *ᵥ y) 1‖ ^ 2 := by
    intro y
    rw [e1, e1, ← Complex.add_re]
    simp only [ReciprocityTheory.GeometryOfNumbersTheory.qC, Fin.sum_univ_two]
    congr 1
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hG00, hG11, hG10]
    linear_combination (-(starRingEnd ℂ (y 0) * y 0)) * hs2
      - (starRingEnd ℂ (y 0) * b * y 1 + starRingEnd ℂ (y 1) * starRingEnd ℂ b * y 0) * hsinv
      - (starRingEnd ℂ (y 1) * y 1) * ht2
      - (starRingEnd ℂ (y 1) * y 1) * b * starRingEnd ℂ b * hsa
      - (starRingEnd ℂ (y 1) * y 1) * (a : ℂ)⁻¹ * hΔe
      - (starRingEnd ℂ (y 1) * y 1) * d * haa
  let L : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) := (Matrix.toLin' M).restrictScalars ℝ
  have hLdet : LinearMap.det L = Δ := by
    simp only [L]
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply]
    simp only [M]
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_ofReal, Real.mul_self_sqrt ha0.le, Real.mul_self_sqrt (div_pos hΔ0 ha0).le]
    field_simp
  have hLne : LinearMap.det L ≠ 0 := by rw [hLdet]; exact hΔ0.ne'
  have hset : {y : Fin 2 → ℂ | ReciprocityTheory.GeometryOfNumbersTheory.qC G y ≤ R ^ 2} =
      L ⁻¹' {u : Fin 2 → ℂ | (∑ i, ‖u i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ R} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, L, LinearMap.coe_restrictScalars,
      Matrix.toLin'_apply, Real.rpow_two, Fin.sum_univ_two]
    rw [key y, ← Real.sqrt_eq_rpow, Real.sqrt_le_left hR.le]
  have hΓ2 : Real.Gamma (2 / 2 + 1) = 1 := by norm_num [Real.Gamma_two]
  have hΓ3 : Real.Gamma (2 * 2 / 2 + 1) = 2 := by
    rw [show (2 * 2 / 2 + 1 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hvol : volume {u : Fin 2 → ℂ | (∑ i, ‖u i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ R} =
      ENNReal.ofReal (R ^ 4 * (Real.pi ^ 2 / 2)) := by
    rw [Complex.volume_sum_rpow_le (Fin 2) (by norm_num : (1 : ℝ) ≤ 2) R]
    simp only [Fintype.card_fin, Nat.cast_ofNat, hΓ2, hΓ3]
    rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hset, MeasureTheory.Measure.addHaar_preimage_linearMap volume hLne, hLdet, hvol,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (by positivity),
    abs_of_pos (inv_pos.2 hΔ0)]
  ring
end GlobalTheory.ShortVec
