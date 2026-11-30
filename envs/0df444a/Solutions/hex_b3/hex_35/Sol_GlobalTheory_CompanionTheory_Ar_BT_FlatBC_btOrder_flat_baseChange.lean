-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.FlatBC.btOrder_flat_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:25.841268+00:00
-- url     : https://prove2.me/submissions/b5acafc0-f7ec-4112-b0b6-99571d2025e4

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
import Theorems.hex_6b.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_BT_FlatBC_flat_inj
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_BT_FlatBC_exists_kappa
import Theorems.hex_23.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_BT_FlatBC_btOrder_le_ext
import Theorems.hex_a6.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_BT_FlatBC_ext_le_btOrder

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
namespace GlobalTheory.CompanionTheory.Ar.BT.FlatBC
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ (algebraMap R R') F → Module.Flat R R' → Γ'.btOrder ⊤ = extOrder (algebraMap R R') (Γ.btOrder ⊤) := by
  intro R _ _ T _ _ Γ R' _ _ _ Γ' F hbc hflat
  obtain ⟨κ, hκ⟩ := exists_kappa (flat_inj (R := R) (R' := R'))
  exact le_antisymm (btOrder_le_ext Γ Γ' F hbc κ hκ) (ext_le_btOrder Γ Γ' F hbc κ hκ)
end GlobalTheory.CompanionTheory.Ar.BT.FlatBC
