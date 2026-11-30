-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.witt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:26:47.955498+00:00
-- url     : https://prove2.me/submissions/5f78b6e7-2ffa-40c7-a8c1-46735943b6d9

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_herm_bvec
import Theorems.hex_a2.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_herm_symm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_herm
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
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
theorem _root_.solution {x y : Fin (2 * r + k + 1) → ℂ} (hx : inWb k r x) (hy : inWb k r y)
    (hn : herm (Hpk k r) x x = herm (Hpk k r) y y) (hα : herm (Hpk k r) x x ≠ herm (Hpk k r) x y) :
    ∃ b : Mat k r, b ∈ UH (Hpk k r) ∧ ColStd b ∧ b *ᵥ x = y := by
  set v := x - y with hv
  set α := herm (Hpk k r) x v with hαd
  have hsub : ∀ w, herm (Hpk k r) w v = herm (Hpk k r) w x - herm (Hpk k r) w y := fun w => by
    simp only [herm, hv, star_sub, sub_dotProduct]
  have hα0 : α ≠ 0 := by rw [hαd, hsub]; exact sub_ne_zero.mpr hα
  have hvW : inWb k r v := fun i hi => by simp [hv, hx i hi, hy i hi]
  have hvv : herm (Hpk k r) v v = α + star α := by
    have e : herm (Hpk k r) v v = herm (Hpk k r) x v - herm (Hpk k r) y v := by
      simp only [herm]; conv_lhs => rw [hv, Matrix.mulVec_sub, dotProduct_sub, ← hv]
    rw [e, hαd, hsub, hsub, star_sub, ← herm_symm x x, ← herm_symm y x, hn]; ring
  set R : Mat k r := vecMulVec v (star v) * Hpk k r with hR
  have hRv : ∀ w, R *ᵥ w = herm (Hpk k r) w v • v := fun w => by
    rw [hR, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, herm]; simp
  have hRH : Rᴴ * Hpk k r = Hpk k r * R := by
    rw [hR, conjTranspose_mul, Hpk_herm, conjTranspose_vecMulVec, star_star, Matrix.mul_assoc]
  have hRR : R * R = herm (Hpk k r) v v • R := by
    ext i j
    have h1 : (R * R) i j = (R *ᵥ (R *ᵥ bvec j)) i := by
      rw [Matrix.mulVec_mulVec]; simp [bvec]
    have h2 : R i j = (R *ᵥ bvec j) i := by simp [bvec]
    rw [h1, Matrix.smul_apply, h2, hRv (bvec j), Matrix.mulVec_smul, hRv v]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨1 - α⁻¹ • R, ?_, fun j hj => ?_, ?_⟩
  · show (1 - α⁻¹ • R)ᴴ * Hpk k r * (1 - α⁻¹ • R) = Hpk k r
    have hs : star α ≠ 0 := star_ne_zero.mpr hα0
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, hRH, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hRR, hvv, Matrix.mul_smul, smul_smul,
      smul_smul, star_inv₀]
    have e : α⁻¹ * (star α)⁻¹ * (α + star α) = (star α)⁻¹ + α⁻¹ := by field_simp
    rw [e, add_smul]; abel
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hRv, herm_bvec j v hj hvW]; simp
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hRv, ← hαd, smul_smul,
      inv_mul_cancel₀ hα0, one_smul, hv]; abel
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
