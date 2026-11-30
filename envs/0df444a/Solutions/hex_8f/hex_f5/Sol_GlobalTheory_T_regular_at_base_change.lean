-- Prove2me | solution 1 for GlobalTheory.T.regular_at_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:34.332145+00:00
-- url     : https://prove2.me/submissions/44337760-eacc-430c-9aed-b47bbc735cd8

import Mathlib
import Definitions.hex_c1.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularAtBaseChange
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_87.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularAtBaseChangeStatement
import Theorems.hex_25.hex_2c.Thm_GlobalTheory_CompanionTheory_Relay_regular_at_base_change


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ (algebraMap R R') F → ∀ κ : FractionRing R →+* FractionRing R', κ.comp (algebraMap R _) = (algebraMap R' _).comp (algebraMap R R') → ∀ (f : T → FractionRing R) (g' : Γ'.G.left), Γ.RegularAt f (F g') → Γ'.RegularAt (fun t => κ (f t)) g' := by
  first | exact @GlobalTheory.CompanionTheory.Relay.regular_at_base_change | exact GlobalTheory.CompanionTheory.Relay.regular_at_base_change | (intros; apply GlobalTheory.CompanionTheory.Relay.regular_at_base_change <;> assumption)
end _root_.GlobalTheory.T
