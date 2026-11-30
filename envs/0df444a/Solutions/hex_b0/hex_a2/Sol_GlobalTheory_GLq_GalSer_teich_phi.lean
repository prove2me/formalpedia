-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.teich_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:52:33.072981+00:00
-- url     : https://prove2.me/submissions/45d800af-870f-4230-87b2-9bbdfc9c7009

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_ff.hex_49.Thm_GlobalTheory_GLq_GalSer_phi_pow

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
theorem _root_.solution (L : LabelDatum g) (τ : ℂ ≃+* ℂ) (x : Fbar g) :
    L.teich (phi L τ x) = τ (L.teich x) := by
  obtain ⟨a, h1, h2⟩ := phi_pow L τ x
  rw [h1, h2]
end GlobalTheory.GLq.GalSer
