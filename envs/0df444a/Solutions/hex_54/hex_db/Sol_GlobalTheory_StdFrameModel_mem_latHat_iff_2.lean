-- Prove2me | solution 2 for GlobalTheory.StdFrameModel.mem_latHat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:57.105607+00:00
-- url     : https://prove2.me/submissions/81fa1adb-06e2-42c4-b194-8513f83a848e

import Mathlib
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
import Theorems.hex_a4.hex_82.Thm_GlobalTheory_StdFrameModel_int_of_mem
import Theorems.hex_f4.hex_35.Thm_GlobalTheory_StdFrameModel_smul_mem
import Theorems.hex_b7.hex_93.Thm_GlobalTheory_StdFrameModel_single_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.principalLevelFrame GlobalTheory.StdFrame
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.StdFrameModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.StdFrame.instCMHostS
variable {D : D7}
namespace GlobalTheory.StdFrameModel
theorem _root_.solution {V : HSp D} (h : OrthFrame V) (y : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) :
    y ∈ latHat D.host.F D.host.E (L0c D V) ↔ ∀ i, sw D (y i) ∈ ReciprocityTheory.Aut.ALint D.host.E := by
  refine ⟨int_of_mem h, fun hy => ?_⟩
  rw [pi_eq_sum_univ' y]
  refine sum_mem fun i _ => ?_
  have := smul_mem h (hy i) _ (single_mem h i)
  rw [RingEquiv.symm_apply_apply] at this
  exact this
end GlobalTheory.StdFrameModel
