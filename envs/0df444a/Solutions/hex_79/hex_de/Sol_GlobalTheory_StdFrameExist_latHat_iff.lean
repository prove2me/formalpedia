-- Prove2me | solution 1 for GlobalTheory.StdFrameExist.latHat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:52.989112+00:00
-- url     : https://prove2.me/submissions/31a139af-2e72-4213-996f-6f1fdd2040a2

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_7f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevels
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
import Theorems.hex_69.hex_c6.Thm_GlobalTheory_StdFrameExist_tmul_one_mem
import Theorems.hex_9d.hex_8d.Thm_GlobalTheory_StdFrameExist_one_tmul_mem
import Theorems.hex_9b.hex_30.Thm_GlobalTheory_StdFrameExist_smul_mem
import Theorems.hex_e5.hex_6b.Thm_GlobalTheory_StdFrameExist_single_mem
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_9c.hex_80.Thm_GlobalTheory_HeckeTrans_unswap_swap
import Theorems.hex_a6.hex_48.Thm_GlobalTheory_LevSplit_one_tmul_mem
import Theorems.hex_64.hex_79.Thm_GlobalTheory_Mem_R3_DatApi_sum_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
theorem _root_.solution (hV : Seed.FrmC.StdLat V) (y : Fin V.rank → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) :
    y ∈ latHat D.host.F D.host.E (L0c D V) ↔ ∀ i, swapAE D (y i) ∈ SI D := by
  constructor
  · intro hy i
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, x, hx, rfl⟩ := hy
      obtain ⟨o, ho⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 D.host.E)).1 ((hV x).1 hx i)
      change (x i ⊗ₜ[D.host.F] a : Lev.EAf D) ∈ SI D
      rw [← ho, show ((algebraMap (𝓞 D.host.E) D.host.E o) ⊗ₜ[D.host.F] a : Lev.EAf D) =
        ((algebraMap (𝓞 D.host.E) D.host.E o) ⊗ₜ[D.host.F] (1 : Formalism.L2.Herm.Af D.host.F)) * ((1 : D.host.E) ⊗ₜ[D.host.F] a) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
      exact (SI D).mul_mem (tmul_one_mem o) (one_tmul_mem ha)
    | zero => rw [Pi.zero_apply, map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [Pi.add_apply, map_add]; exact add_mem hy hz
    | neg y _ hy => rw [Pi.neg_apply, map_neg]; exact neg_mem hy
  · intro hy
    rw [pi_eq_sum_univ' y]
    refine sum_mem fun i _ => ?_
    have := smul_mem hV (hy i) _ (single_mem hV i)
    rwa [GlobalTheory.HeckeTrans.unswap_swap] at this
end GlobalTheory.StdFrameExist
