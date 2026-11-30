-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.mem_rootsBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:28:30.105285+00:00
-- url     : https://prove2.me/submissions/9fa4d67f-1690-4f3a-b895-d1f4e1f2d4bb

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.GalSer
theorem _root_.solution {f : (ZMod g)[X]} (hf : f ≠ 0) {x : Fbar g} : x ∈ rootsBar f ↔ aeval x f = 0 := by
  have := mem_aroots (p := f) (S := Fbar g) (a := x)
  rw [aroots_def] at this
  rw [rootsBar, this]
  exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩
end GlobalTheory.GLq.GalSer
