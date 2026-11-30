-- Prove2me | solution 1 for GlobalTheory.GLm.isChar_comp_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:29:24.689949+00:00
-- url     : https://prove2.me/submissions/34e2b965-2010-44ea-a983-9a845a7934d3

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepCompHomAndMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm
namespace GlobalTheory.GLm
theorem _root_.solution {G M : Type} [Group G] [Group M] (π : G →* M) (χ : M → ℂ)
    (h : IsChar χ) : IsChar (fun x => χ (π x)) := by
  obtain ⟨V, hV⟩ := h
  exact ⟨FDRep.of (V.ρ.comp π), fun x => hV (π x)⟩
end GlobalTheory.GLm
