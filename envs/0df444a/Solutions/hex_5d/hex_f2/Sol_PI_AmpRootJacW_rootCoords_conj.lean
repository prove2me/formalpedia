-- Prove2me | solution 1 for PI.AmpRootJacW.rootCoords_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:24:50.995179+00:00
-- url     : https://prove2.me/submissions/7014e842-3d91-4fdc-a13a-0c7eb1cb3290

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_89.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_SUpPowEqZero
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Theorems.hex_59.hex_c9.Thm_PI_AmpRootJacW_rootPat_lt
import Theorems.hex_f9.hex_b4.Thm_PI_AmpRootJacW_flag_eq_one_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_ff.hex_8f.Thm_P2M_PI_AmpRootCommon_pt__invol_817c08619e32
import Theorems.hex_bc.hex_72.Thm_P2M_PI_AmpRootCommon_pt__ne_1da47916dca9
import Theorems.hex_1d.hex_6b.Thm_PI_AmpRootCommon_flag_rel_Rset
import Theorems.hex_7f.hex_2d.Thm_PI_AmpRootCommon_zhat_pt
import Theorems.hex_b0.hex_4f.Thm_PI_AmpRootJacW_mul_gInv
import Theorems.hex_1f.hex_f8.Thm_PI_AmpRootJacW_sUp_vM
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
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open PI PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpRootJacW
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    {g₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {p : Point ℂ (r + 1)}
    (hg : g₀ ∈ UH (Hpk k r)) (hP : ZhatO k r z z' g₀ = ptMat p)
    {x : Mt k r} (hx : Matrix.of x ∈ Rset k r g₀) :
    rootCoords k r z p (fun i j => (g₀ * Matrix.of x * g₀⁻¹) i j) = phiR p (rootCoords k r z' p x) := by
  have hF' : flagMat k r z' (Matrix.of x) = 1 + vM (rootPat p) (rootCoords k r z' p x) :=
    flag_eq_one_add hz hz' hg hP hx
  have hG : (1 + vM (rootPat p) (rootCoords k r z' p x)) * gInv (vM (rootPat p) (rootCoords k r z' p x)) = 1 :=
    mul_gInv (sUp_vM (rootPat p) (rootPat_lt p) _)
  have hrel := flag_rel_Rset hz hz' hg hx
  rw [hF'] at hrel
  have key : (flagMat k r z (g₀ * Matrix.of x * g₀⁻¹))ᴴ * Zhat k r z z' g₀ =
      Zhat k r z z' g₀ * gInv (vM (rootPat p) (rootCoords k r z' p x)) := by
    calc _ = (flagMat k r z (g₀ * Matrix.of x * g₀⁻¹))ᴴ * Zhat k r z z' g₀ *
          ((1 + vM (rootPat p) (rootCoords k r z' p x)) * gInv (vM (rootPat p) (rootCoords k r z' p x))) := by
          rw [hG, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hrel]
  have inj : ∀ a b : Fin (r + 1), ptσ p a = ptσ p b ↔ a = b := fun a b =>
    ⟨fun h => by simpa only [ptσ_invol] using congrArg (ptσ p) h, fun h => h ▸ rfl⟩
  funext q
  have e := congrFun (congrFun key q.1.2) (ptσ p q.1.1)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, zhat_pt hP, inj, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  have e2 := congrArg star e
  simp only [star_mul', star_star] at e2
  have hne : star (ptζ p q.1.1) ≠ 0 := star_ne_zero.mpr (ptζ_ne p _)
  show flagMat k r z (g₀ * Matrix.of x * g₀⁻¹) q.1.1 q.1.2 =
    star (ptζ p q.1.2) / star (ptζ p q.1.1) *
      star (gInv (vM (rootPat p) (rootCoords k r z' p x)) (ptσ p q.1.2) (ptσ p q.1.1))
  field_simp
  linear_combination e2
end PI.AmpRootJacW
