-- Prove2me | solution 1 for GlobalTheory.T.exists_base_change_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:23:40.784455+00:00
-- url     : https://prove2.me/submissions/2f3ca646-3e7b-4bf5-9e15-830e85509202

import Mathlib
import Definitions.hex_a6.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBaseChangeGroup
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_9e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBaseChangeGroupStatement
import Theorems.hex_f3.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_BT_QFGroup_exists_isBaseChange_of_injective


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (R' : Type) [CommRing R'] [IsDomain R'] (φ : R →+* R'), Function.Injective φ → ∃ (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ φ F := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.QFGroup.exists_isBaseChange_of_injective | exact GlobalTheory.CompanionTheory.Ar.BT.QFGroup.exists_isBaseChange_of_injective | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.QFGroup.exists_isBaseChange_of_injective <;> assumption)
end _root_.GlobalTheory.T
