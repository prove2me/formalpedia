-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_EGlue_PairT__ap__add_b79939ed48cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:12:26.027217+00:00
-- url     : https://prove2.me/submissions/de227c5f-1524-4829-8997-239df2c93dae

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_a1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypes
import Definitions.hex_23.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSecondStep
import Theorems.hex_4a.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_PairT__sl__eq_a6bbf4d95746
import Theorems.hex_05.hex_1c.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_PairT__sl__val_9a4c46f846c4
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.PairT₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {U₁ : Submodule ℂ (Sm E a)} {U₂ : Submodule ℂ (Sm E b)} {F G : H E a b → ℂ}
namespace GlobalTheory.CompanionTheory.EGlue.PairT₂
theorem _root_.solution (hS : PairSlices) (T : Sm E b →ₗ[ℂ] Sm E b) (hF : F ∈ pairSpace U₁ U₂)
    (hG : G ∈ pairSpace U₁ U₂) : ap₂ T (F + G) = ap₂ T F + ap₂ T G := by
  funext x
  have e : sl₂ (F + G) x.1 = sl₂ F x.1 + sl₂ G x.1 := sl₂_eq (by
    funext y
    exact congrArg₂ (· + ·) (sl₂_val hS hF x.1 y) (sl₂_val hS hG x.1 y))
  change (T (sl₂ (F + G) x.1)).1 x.2 = _
  rw [e, map_add]
  rfl
end GlobalTheory.CompanionTheory.EGlue.PairT₂
