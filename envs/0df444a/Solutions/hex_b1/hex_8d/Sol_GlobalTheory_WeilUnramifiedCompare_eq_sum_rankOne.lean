-- Prove2me | solution 1 for GlobalTheory.WeilUnramifiedCompare.eq_sum_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:35:46.389172+00:00
-- url     : https://prove2.me/submissions/485a2005-b623-4fe7-8c45-5e314e832e93

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsResolution
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
import Theorems.hex_2f.hex_20.Thm_GlobalTheory_WeilUnramifiedCompare_liftMul_apply
import Theorems.hex_46.hex_a3.Thm_GlobalTheory_WeilUnramifiedCompare_liftOff_finPart
import Theorems.hex_35.hex_04.Thm_GlobalTheory_WeilUnramifiedCompare_mapUp_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.WeilUnramifiedCompare
open GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown (offS homInt homLat latFin latFinAA mapUp mapDown locPart gramFin AEf vacSign vacSignOf theta0
  HyperspecialFixesVacuum HomLatSelfDual mapUp_add mapUp_neg mapUp_zero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.WeilUnramifiedCompare
theorem _root_.solution (A B : HSp D) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) {x : WA A B}
    (hx : x ∈ offS A B S) {n : ℕ} {p q : Fin n → Fin A.rank → D.host.E}
    (hpq : ∀ i i', ∑ k, star (q k i) * ∑ l, A.gram i' l * p k l = if i = i' then 1 else 0) :
    x = ∑ k, (Matrix.of fun i j => liftMul D.host.F S (star (q k i))
      ((mapUp A B x).mulVec (fun l => (1 : Af D.host.F) ⊗ₜ[D.host.F] p k l) j) : WA A B) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.of_apply, liftMul_apply]
  refine (liftOff_finPart S (x i j) (hx.1 i j) fun v hv => hx.2 v hv i j).symm.trans
    (Eq.trans (congrArg _ ?_) (map_sum ((liftOff D.host.F S).rTensor D.host.E) _ _))
  simp only [mapUp_mulVec, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finset.sum_comm]
  have : ∀ i', ∑ k, ∑ l, ((1 : Af D.host.F) ⊗ₜ[D.host.F] star (q k i)) *
      (finPart D (x i' j) * ((1 : Af D.host.F) ⊗ₜ[D.host.F] (A.gram i' l * p k l))) =
      if i = i' then finPart D (x i' j) else 0 := by
    intro i'
    have e : ∑ k, ∑ l, ((1 : Af D.host.F) ⊗ₜ[D.host.F] star (q k i)) *
        (finPart D (x i' j) * ((1 : Af D.host.F) ⊗ₜ[D.host.F] (A.gram i' l * p k l))) =
        finPart D (x i' j) * ((1 : Af D.host.F) ⊗ₜ[D.host.F] (∑ k, star (q k i) * ∑ l, A.gram i' l * p k l)) := by
      simp only [Finset.mul_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [mul_left_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [e, hpq]
    split_ifs
    · rw [← Algebra.TensorProduct.one_def, mul_one]
    · rw [TensorProduct.tmul_zero, mul_zero]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end GlobalTheory.WeilUnramifiedCompare
