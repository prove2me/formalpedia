-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces.GoodAll.goodTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:42:24.676752+00:00
-- url     : https://prove2.me/submissions/a8ffc757-db64-4cce-b5c7-0f4392fb0ca4

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
  (bkP : BlochKatoReduction.Gen.BKPh X) (E : IntegralHeckeForms.ExpDat Y)
variable {Y bkP E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces
namespace GoodAll
theorem _root_.solution {N0 : X.Tw → ℕ} {i : X.Tw} {eps' : ℝ}
    {S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b)} {A Q : Finset (PlE D.host)} {k' : ℕ}
    {ψ' : X.RCG i Q →* (X.Ok i k')ˣ} (h : GoodAll Y bkP E N0 i eps' S A Q k' ψ') :
    IntegralHeckeForms.GoodTw Y bkP E N0 i eps' S A Q k' ψ' := by
  have := h 1 isCoprime_one_left
  rwa [zpow_one] at this
end GoodAll
end GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces
