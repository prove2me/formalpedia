-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.teich_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:25:17.295089+00:00
-- url     : https://prove2.me/submissions/3b9583a7-959b-4c4e-a539-a6fd93afa453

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
theorem _root_.solution (L : LabelDatum g) {x : Fbar g} (hx : x ≠ 0) : L.teich x ≠ 0 := by
  intro h
  have h2 : L.teich x * L.teich x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  rw [h, zero_mul] at h2
  exact zero_ne_one h2
end GlobalTheory.GLq.GalSer
