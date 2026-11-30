-- Prove2me | solution 1 for GlobalTheory.T.exists_denominator_btOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:30:47.854131+00:00
-- url     : https://prove2.me/submissions/65e0c4ba-e1cd-4bd9-a3d6-10199c2768a5

import Mathlib
import Definitions.hex_eb.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorBtOrder
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_02.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorBtOrderStatement
import Theorems.hex_aa.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_BT_btOrder_full_rank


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T), ∃ d : R, d ≠ 0 ∧ ∀ f : T → R, d • f ∈ Γ.btOrder ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.btOrder_full_rank | exact GlobalTheory.CompanionTheory.Ar.BT.btOrder_full_rank | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.btOrder_full_rank <;> assumption)
end _root_.GlobalTheory.T
