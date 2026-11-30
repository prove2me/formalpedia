-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.FlatBC.ext_le_btOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:39.650436+00:00
-- url     : https://prove2.me/submissions/e53f837d-f10a-430b-859e-79e757f54c25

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
import Theorems.hex_ff.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_BT_FlatBC_valAt_map
import Theorems.hex_54.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_BT_FlatBC_mem_btOrder_iff
import Theorems.hex_23.hex_0b.Thm_GlobalTheory_T_base_change_points_compat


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
variable {R' : Type} [CommRing R'] [IsDomain R'] [Algebra R R']
namespace GlobalTheory.CompanionTheory.Ar.BT.FlatBC
theorem _root_.solution [Finite T] (Γ : QFGroup R T) (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left)
    (hbc : Γ'.IsBaseChange Γ (algebraMap R R') F)
    (κ : FractionRing R →+* FractionRing R')
    (hκ : κ.comp (algebraMap R _) = (algebraMap R' _).comp (algebraMap R R')) :
    extOrder (algebraMap R R') (Γ.btOrder ⊤) ≤ Γ'.btOrder ⊤ := by
  have hκ' : ∀ r, κ (algebraMap R _ r) = algebraMap R' (FractionRing R') (algebraMap R R' r) :=
    fun r => congr($hκ r)
  refine Algebra.adjoin_le ?_
  rintro _ ⟨f, hf, rfl⟩
  refine (mem_btOrder_iff Γ' _).2 fun t => ?_
  obtain ⟨s, hs⟩ := (mem_btOrder_iff Γ f).1 hf t
  refine ⟨(F.appLE ⊤ ⊤ (top_le_pre _)).hom s, fun h hh => ?_⟩
  rw [← valAt_comp (Γ'.pt h).left F ⊤ ⊤ _ _ (top_le_pre _),
    valAt_congr (GlobalTheory.T.base_change_points_compat R T Γ R' Γ' F hbc κ hκ h) _ _ (top_le_pre _),
    valAt_map κ _ _ (top_le_pre _), hs h, hκ']
end GlobalTheory.CompanionTheory.Ar.BT.FlatBC
