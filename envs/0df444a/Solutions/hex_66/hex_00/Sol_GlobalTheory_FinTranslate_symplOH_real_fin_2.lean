-- Prove2me | solution 2 for GlobalTheory.FinTranslate.symplOH_real_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:06.545023+00:00
-- url     : https://prove2.me/submissions/4ae74a09-d64b-4745-92a2-2c823e3979e9

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Theorems.hex_04.hex_c1.Thm_GlobalTheory_FinTranslate_symplOH_skew
import Theorems.hex_32.hex_73.Thm_GlobalTheory_FinTranslate_symplOH_fin_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinTranslate
open GlobalTheory.DualPairCheck
variable {D : D7}
variable (S T : HSp D)
variable {S T}
namespace GlobalTheory.FinTranslate
theorem _root_.solution {u v : WO S T} (hu : u.map (infPart D) = 0) (hv : v.map (finPart D) = 0) :
    symplOH S T v u = 0 := by
  rw [symplOH_skew, symplOH_fin_real hu hv, neg_zero]
end GlobalTheory.FinTranslate
