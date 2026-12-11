-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EGlue.TensorOne.sl_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:19:52.399118+00:00
-- url     : https://prove2.me/submissions/c0c8a531-10d7-4494-817c-f8777218ea7f

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_4d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFirstStep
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.TensorOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {U₁ : Submodule ℂ (Sm E a)} {U₂ : Submodule ℂ (Sm E b)}
namespace GlobalTheory.CompanionTheory.EGlue.TensorOne
theorem _root_.solution (hS : PairSlices) {F : H E a b → ℂ} (hF : F ∈ pairSpace U₁ U₂) (m : GA E b) (y : GA E a) :
    (sl₁ F m).1 y = F (y, m) :=
  congrFun ((hS E a b U₁ U₂ F hF).1 m).2 y
end GlobalTheory.CompanionTheory.EGlue.TensorOne
