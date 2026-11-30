-- Prove2me | solution 1 for GlobalTheory.T.finite_open_hopf_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:26:28.351565+00:00
-- url     : https://prove2.me/submissions/1bb96b29-2b11-41df-9b60-2afd48971ce0

import Mathlib
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_21.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrderStatement
import Theorems.hex_8a.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_hopfOrder_of_finOpenSub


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U : Γ.G.left.Opens), Γ.IsFinOpenSub U → ∃ (H : Subgroup T) (A : Subalgebra R (H → R)), (∀ t, t ∈ H ↔ ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U) ∧ IsHopfOrder A ∧ ∀ f : H → R, f ∈ A ↔ ∃ s : Γ(Γ.G.left, U), ∀ (t : H) (h : ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U), valAt (Γ.pt t).left U h s = algebraMap R _ (f t) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.SubOrder.hopfOrder_of_finOpenSub | exact GlobalTheory.CompanionTheory.Ar.BT.SubOrder.hopfOrder_of_finOpenSub | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.SubOrder.hopfOrder_of_finOpenSub <;> assumption)
end _root_.GlobalTheory.T
