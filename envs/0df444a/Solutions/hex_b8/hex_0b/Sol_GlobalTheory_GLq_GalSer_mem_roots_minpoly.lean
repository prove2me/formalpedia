-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.mem_roots_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:52:17.208796+00:00
-- url     : https://prove2.me/submissions/e86cacf4-5eca-416c-abbc-7ca8d0a88842

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_af.hex_75.Thm_GlobalTheory_GLq_GalSer_mem_rootsBar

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
theorem _root_.solution {x y : Fbar g} :
    y ∈ rootsBar (minpoly (ZMod g) x) ↔ ∃ s : Fbar g ≃ₐ[ZMod g] Fbar g, s x = y := by
  have hi : IsIntegral (ZMod g) x := Algebra.IsIntegral.isIntegral x
  rw [mem_rootsBar (minpoly.ne_zero hi)]
  constructor
  · exact minpoly.exists_algEquiv_of_root' hi.isAlgebraic
  · rintro ⟨s, rfl⟩
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
end GlobalTheory.GLq.GalSer
