-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.nodup_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:57:07.991479+00:00
-- url     : https://prove2.me/submissions/367ccd4a-0cb6-4a78-9ced-6e7bd5558a05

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
theorem _root_.solution (x : Fbar g) : (rootsBar (minpoly (ZMod g) x)).Nodup := by
  have hi : IsIntegral (ZMod g) x := Algebra.IsIntegral.isIntegral x
  haveI : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  exact nodup_roots (PerfectField.separable_of_irreducible (minpoly.irreducible hi)).map
end GlobalTheory.GLq.GalSer
