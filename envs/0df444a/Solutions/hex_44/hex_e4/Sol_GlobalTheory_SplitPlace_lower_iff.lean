-- Prove2me | solution 1 for GlobalTheory.SplitPlace.lower_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:12:44.670419+00:00
-- url     : https://prove2.me/submissions/24771a70-213a-4872-a66b-0a4db868cf1b

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValEqExpNegOne
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_cf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySupportedEquiv
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AntitoneZeroOneEqOfSumEq
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetReps
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Theorems.hex_bd.hex_b1.Thm_GlobalTheory_SplitPlace_fm_inv_vec
import Theorems.hex_3e.hex_43.Thm_GlobalTheory_SplitPlace_fm_vec_inv
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_84.hex_db.Thm_GlobalTheory_SplitPlace_idem_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitPlace
variable {D : D7}
namespace GlobalTheory.SplitPlace
theorem _root_.solution {e : Formalism.L2.Theta.AE D} (he : e * e = e) (V : HSp D) (c : RF D) (α : GA D V) :
    (∀ y ∈ LamHat V, ∃ z ∈ LamHat V, (fun a => finPart D e * (c * y a)) =
      fun a => finPart D e * (finMat D.sp.cm.sig V.gram α).mulVec z a) ↔
      ∀ y ∈ LamHat V, (finPart D e * c) • fm V α⁻¹ *ᵥ y ∈ LamHat V := by
  refine forall₂_congr fun y hy => ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨z, hz, h⟩
    have h1 : finPart D e • c • y = finPart D e • fm V α *ᵥ z := h
    rw [← Matrix.mulVec_smul, mul_smul, h1, Matrix.mulVec_smul, fm_inv_vec]
    exact smul_mem V (idem_mem he) hz
  · change finPart D e • c • y = finPart D e • fm V α *ᵥ _
    rw [Matrix.mulVec_smul, fm_vec_inv, smul_smul, smul_smul, ← mul_assoc, ← map_mul, he]
end GlobalTheory.SplitPlace
