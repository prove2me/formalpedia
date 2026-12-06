-- Prove2me | solution 1 for GlobalTheory.StdFrameExist.smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:24:27.431713+00:00
-- url     : https://prove2.me/submissions/a21e4b3b-7492-4b33-981d-37a7f40ffd5c

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_7f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevels
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
import Theorems.hex_60.hex_ab.Thm_GlobalTheory_StdFrameExist_smul_gen
import Theorems.hex_b2.hex_51.Thm_GlobalTheory_StdFrameExist_smul_closure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.StdFrameExist
variable {D : D7}
variable {V : HSp D}
namespace GlobalTheory.StdFrameExist
theorem _root_.solution (hV : Seed.FrmC.StdLat V) {r : Lev.EAf D} (hr : r ∈ SI D) :
    ∀ w ∈ latHat D.host.F D.host.E (L0c D V), GlobalTheory.HeckeTrans.unswap D r • w ∈ latHat D.host.F D.host.E (L0c D V) := by
  refine smul_closure (GlobalTheory.HeckeTrans.unswap D) _ _ (fun r hr w hw => ?_) hr
  rcases hr with ⟨⟨_, o, rfl⟩, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩
  · refine smul_gen _ _ (fun a ha x hx => AddSubgroup.subset_closure ⟨a, ha, (algebraMap (𝓞 D.host.E) D.host.E o) • x, ?_, ?_⟩) hw
    · refine (hV _).2 fun i => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      exact (RingOfIntegers.isIntegral_coe o).mul ((hV x).1 hx i)
    · funext i
      change ((1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) ⊗ₜ[D.host.F] (algebraMap (𝓞 D.host.E) D.host.E o)) * (a ⊗ₜ[D.host.F] x i) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
  · refine smul_gen _ _ (fun a ha x hx => AddSubgroup.subset_closure ⟨b * a, fun v => ?_, x, hx, ?_⟩) hw
    · rw [map_mul]
      exact mul_mem (hb v) (ha v)
    · funext i
      change ((b : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) * (a ⊗ₜ[D.host.F] x i) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
end GlobalTheory.StdFrameExist
