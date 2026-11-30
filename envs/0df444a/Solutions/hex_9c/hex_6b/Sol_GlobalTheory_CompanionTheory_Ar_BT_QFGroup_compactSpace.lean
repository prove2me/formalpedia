-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.QFGroup.compactSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:56.509415+00:00
-- url     : https://prove2.me/submissions/97d8661a-2ef0-4494-a6a1-2c509e4bd4bb

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_eb.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorBtOrder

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT
namespace QFGroup
theorem _root_.solution (Γ : QFGroup R T) : CompactSpace Γ.G.left := by
  obtain ⟨π, hπ⟩ : ∃ π : Γ.G.left ⟶ Spec (CommRingCat.of R), π = Γ.G.hom := ⟨_, rfl⟩
  have : QuasiCompact π := hπ ▸ Γ.quasiCompact
  exact QuasiCompact.compactSpace_of_compactSpace π
end QFGroup
end GlobalTheory.CompanionTheory.Ar.BT
