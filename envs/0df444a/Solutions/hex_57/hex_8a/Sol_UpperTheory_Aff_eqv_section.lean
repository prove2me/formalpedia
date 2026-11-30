-- Prove2me | solution 1 for UpperTheory.Aff.eqv_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:20.131135+00:00
-- url     : https://prove2.me/submissions/5f875e14-8b3e-4d3e-92f7-12f9c7face58

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Aff
variable (D : Type) [CommRing D]
variable {D}
variable (D)
open LateralTheory.E.t_E6Cut
variable {R : Type} [CommRing R] (F : Shv R)
namespace UpperTheory.Aff
theorem _root_.solution {E E' : Spc} (s : E ⟶ E') (p : E' ⟶ E) (h : s ≫ p = 𝟙 E) (hp : Eqv R p F) : Eqv R s F := by
  intro n
  have hl : Function.LeftInverse (pull R s F n) (pull R p F n) := fun x => by
    rw [← pull_comp, h, pull_id]
  refine (Function.bijective_iff_has_inverse).2 ⟨pull R p F n, ?_, hl⟩
  exact fun y => by
    obtain ⟨x, rfl⟩ := (hp n).2 y
    rw [hl x]
end UpperTheory.Aff
