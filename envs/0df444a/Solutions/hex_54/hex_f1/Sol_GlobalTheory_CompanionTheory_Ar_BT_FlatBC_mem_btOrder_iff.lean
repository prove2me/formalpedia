-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.FlatBC.mem_btOrder_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:42:34.518635+00:00
-- url     : https://prove2.me/submissions/b7c0ca5f-ba27-4c15-ac60-9bf546773a3e

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_38.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompatStatement
import Definitions.hex_8b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemBtOrderIffBtSetStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_d7.hex_15.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExtensionOrderEqSpanStatement
import Definitions.hex_b5.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderFlatBaseChange
import Theorems.hex_fc.hex_01.Thm_GlobalTheory_T_mem_btOrder_iff_btSet
import Theorems.hex_36.hex_b9.Thm_GlobalTheory_T_regular_function_iff_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.FlatBC
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.FlatBC
theorem _root_.solution [Finite T] (Γ : QFGroup R T) (f : T → R) :
    f ∈ Γ.btOrder ⊤ ↔ ∀ t, (fun h => algebraMap R (FractionRing R) (f (t * h))) ∈ secFn Γ := by
  rw [GlobalTheory.T.mem_btOrder_iff_btSet R T Γ ⊤ f]
  refine forall_congr' fun t => ?_
  have := GlobalTheory.T.regular_function_iff_section R T Γ ⊤ (fun h => algebraMap R (FractionRing R) (f (t * h)))
  exact this
end GlobalTheory.CompanionTheory.Ar.BT.FlatBC
