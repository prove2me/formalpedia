-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.lt_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:58:11.801328+00:00
-- url     : https://prove2.me/submissions/1677f76d-c237-466f-9cc1-9a9f19548e0b

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_84.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia
section SlopeTestRemainingChoices
variable {R : Type} [CommRing R]
private theorem ltd_wt_neg_iff (a b : Fin 3) : wt a b < 0 ↔ b < a := by
  revert a b; decide
end SlopeTestRemainingChoices
end UpperTheory.V.UnitaryThreeInertia
end

set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution :
    ∀ {R : Type} [CommRing R] [Finite R], ∃ (B : Subgroup (GG 3 R)) (dg : B →* GG 3 R),
      (∀ x : GG 3 R, x ∈ B ↔ ∀ a b, wt a b < 0 → x.mat a b = 0) ∧
      ∀ x : B, (dg x).right = (x : GG 3 R).right ∧ (dg x).mat = Matrix.diagonal fun a => (x : GG 3 R).mat a a := by
  intro R _ _
  refine ⟨Bor R, dgHom R, fun x => ?_, fun x => ⟨rfl, rfl⟩⟩
  exact ⟨fun h a b hab => h ((ltd_wt_neg_iff a b).1 hab), fun h a b hab => h a b ((ltd_wt_neg_iff a b).2 hab)⟩
end UpperTheory.V.UnitaryThreeInertia
