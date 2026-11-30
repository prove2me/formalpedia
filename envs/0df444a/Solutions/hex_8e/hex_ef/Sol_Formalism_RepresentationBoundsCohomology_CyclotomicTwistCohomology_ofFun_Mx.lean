-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.ofFun_Mx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:55:35.141343+00:00
-- url     : https://prove2.me/submissions/be8cf15c-cad4-4ee7-a3fb-e2dc519f633b

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] {G : Type} [Group G] {OC : Type} [CommRing OC] [Algebra ℤ_[ℓ] OC]
    (actO : G →* (OC ≃ₐ[ℤ_[ℓ]] OC)) {r : ℕ} (Um : G → Matrix (Fin r) (Fin r) OC)
    (h : Um 1 = 1 ∧ ∀ g h, Um (g * h) = (Um h).map (actO g) * Um g) : (SL.ofFun actO Um).Mx = Um := by
  unfold SL.ofFun
  rw [dif_pos h]
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
