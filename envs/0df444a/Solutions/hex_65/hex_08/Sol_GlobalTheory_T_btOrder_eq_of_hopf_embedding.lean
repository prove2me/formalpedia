-- Prove2me | solution 1 for GlobalTheory.T.btOrder_eq_of_hopf_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:19:54.978445+00:00
-- url     : https://prove2.me/submissions/016f0fde-1a25-4b56-b480-4f9e591bda7e

import Mathlib
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqOfHopfEmbedding
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_ba.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqOfHopfEmbeddingStatement
import Theorems.hex_72.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_BT_btOrder_eq_of_open_cover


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (A : Subalgebra R (T → R)), IsHopfOrder A → ∀ (j : Γ.G.left ⟶ Spec (CommRingCat.of A)), Γ.IsEmb A j → IsOpenImmersion j → Γ.TranslatesCover A j ⊤ → Γ.btOrder ⊤ = A := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.btOrder_eq_of_open_cover | exact GlobalTheory.CompanionTheory.Ar.BT.btOrder_eq_of_open_cover | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.btOrder_eq_of_open_cover <;> assumption)
end _root_.GlobalTheory.T
