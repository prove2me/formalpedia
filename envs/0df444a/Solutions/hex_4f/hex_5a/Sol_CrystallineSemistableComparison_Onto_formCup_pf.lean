-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.formCup_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:28:47.057755+00:00
-- url     : https://prove2.me/submissions/4be5a991-8007-4028-ba86-3edd3f831726

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a9.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormCup
import Theorems.hex_4a.hex_05.Thm_CrystallineSemistableComparison_Onto_FormCupProduct_key
import Theorems.hex_47.hex_2a.Thm_CrystallineSemistableComparison_Onto_FormCupProduct_term_eq
import Theorems.hex_4c.hex_61.Thm_CrystallineSemistableComparison_P_cup_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT FormCupProduct
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : FormCup := by
  intro K _ Z q V a a' g₀ h₀ g h x y hx hy Hx Hy
  let P : CH.Pairing ((inU q V).ι ⋙ G q a) ((inU q V).ι ⋙ G q a') ((inU q V).ι ⋙ G q (a + a')) :=
    ⟨fun T => (grOk (smFun Z q) (rfl : a + a' = a + a')).pair.μ T.obj, fun φ => (grOk (smFun Z q) rfl).pair.nat φ.hom⟩
  obtain ⟨hz, ez⟩ := CrystallineSemistableComparison.P.cup_cls P rfl x y hx hy
  refine ⟨hz, fun Λ => ?_⟩
  obtain ⟨f, hf, ef, hfs⟩ := Hx Λ
  obtain ⟨f', hf', ef', hfs'⟩ := Hy Λ
  obtain ⟨hz', ez'⟩ := CrystallineSemistableComparison.P.cup_cls P rfl f f' hf hf'
  refine ⟨P.cupC rfl f f', hz', ez.symm.trans ((congrArg₂ (P.cup rfl) ef ef').trans ez'), fun s => ?_⟩
  change ((grOk (smFun Z q) (rfl : a + a' = a + a')).mul (CH.term _ s f (CH.front rfl) (CH.front_mono rfl))
    (CH.term _ s f' (CH.back rfl) (CH.back_mono rfl))).1 = _
  rw [term_eq Λ f g₀ g hfs s _ (CH.front_mono rfl), term_eq Λ f' h₀ h hfs' s _ (CH.back_mono rfl), MulOk.mul_mk]
  exact Ideal.Quotient.eq.2 (key Λ g₀ h₀ g h s)
end CrystallineSemistableComparison.Onto
