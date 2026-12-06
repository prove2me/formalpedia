-- Prove2me | solution 1 for P2M_GlobalTheory_BSP_mem__Locus_f10841b18cbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:24:17.021707+00:00
-- url     : https://prove2.me/submissions/3964e500-415d-48f9-b4f3-1151c198da30

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism
open GlobalTheory GlobalTheory.BSP
variable (l : ℕ) {A B : Type} [CommRing A] [CommRing B]
variable {l} [hl : Fact l.Prime]
namespace GlobalTheory.BSP
theorem _root_.solution {D : Delta l A} {D' : Delta l B} {f : A →+* B} {a : A} :
    a ∈ δLocus D D' f ↔ f (D.δ a) = D'.δ (f a) :=
  ⟨fun h => congrArg W2.snd h, fun h => W2.ext rfl h⟩
end GlobalTheory.BSP
