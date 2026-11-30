-- Prove2me | solution 1 for GlobalTheory.NormSum.Expand.conj_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:05:39.291252+00:00
-- url     : https://prove2.me/submissions/525c5b68-a67f-4e54-87f6-9a27862a3576

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}
namespace GlobalTheory.NormSum.Expand
theorem _root_.solution {R : Type} [CommRing R] (O : Subring R) {N N' : ℕ} (g : GL (Fin N) R) (g' : GL (Fin N') R)
    (S A w : Matrix (Fin N') (Fin N) R) (M n n' : ℕ)
    (h : ∀ i j, (n : R) * (g : Matrix (Fin N) (Fin N) R) i j ∈ O)
    (h' : ∀ i j, (n' : R) * ((g'⁻¹ : GL (Fin N') R) : Matrix (Fin N') (Fin N') R) i j ∈ O)
    (hS : ∀ i j, S i j ∈ O) (hw : ∀ i j, w i j ∈ O)
    (he : ∀ i j, A i j - ((g' : Matrix (Fin N') (Fin N') R) * S *
      ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R)) i j = ((M * (n' * n) : ℕ) : R) * w i j)
    (x : Fin N → R) (hx : ∀ i, ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R).mulVec x i ∈ O) :
    ∀ i, ((g'⁻¹ : GL (Fin N') R) : Matrix (Fin N') (Fin N') R).mulVec (A.mulVec x) i ∈ O := by
  set u := ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R).mulVec x with hu
  have hxu : x = (g : Matrix (Fin N) (Fin N) R).mulVec u := by
    rw [hu, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have h2 : A = (g' : Matrix (Fin N') (Fin N') R) * S *
    ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) + ((M * (n' * n) : ℕ) : R) • w := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← he]
    ring
  have h3 : ((g'⁻¹ : GL (Fin N') R) : Matrix (Fin N') (Fin N') R) * A *
      (g : Matrix (Fin N) (Fin N) R) = S + (M : R) •
        (((n' : R) • ((g'⁻¹ : GL (Fin N') R) : Matrix (Fin N') (Fin N') R)) * w *
          ((n : R) • (g : Matrix (Fin N) (Fin N) R))) := by
    rw [h2, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (g : Matrix (Fin N) (Fin N) R),
      ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel, Units.val_one, Units.val_one,
      Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 2
    push_cast; ring
  rw [hxu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h3]
  intro i
  rw [Matrix.mulVec, dotProduct]
  refine sum_mem fun j _ => mul_mem ?_ (hx j)
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine add_mem (hS i j) (mul_mem (natCast_mem _ _) ?_)
  rw [Matrix.mul_apply]
  refine sum_mem fun k _ => mul_mem ?_ (h k j)
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem (h' i l) (hw l k)
end GlobalTheory.NormSum.Expand
