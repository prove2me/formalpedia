-- Prove2me | solution 1 for GlobalTheory.VacFactor.evalV_setAt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:02:03.692306+00:00
-- url     : https://prove2.me/submissions/15ad51c2-40c4-42be-a8fe-7e6e4472cced

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Definitions.hex_f1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUniqueProductEigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open scoped Classical
open GlobalTheory GlobalTheory.VacFactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.VacFactor
theorem _root_.solution (y : κ → Af F) {v u : Pl F} (h : u ≠ v) (z : κ → Fv F v) (i : κ) :
    evalV F u (setAt y v z i) = evalV F u (y i) := by
  rw [setAt, map_add, evalV_singleFin_ne h, add_zero]
end GlobalTheory.VacFactor
