-- Prove2me | solution 1 for LateralTheory.E.CechSigmaProof.eqv_of_comp_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:49.623387+00:00
-- url     : https://prove2.me/submissions/f298f356-2fbc-4197-8556-d2f1caabfa68

import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
import Definitions.hex_7a.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight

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
open LateralTheory LateralTheory.E LateralTheory.E.CechSigmaProof
variable {R : Type} [CommRing R] {F : Shv R}
namespace LateralTheory.E.CechSigmaProof
theorem _root_.solution {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} (hf : Eqv R f F) (hfg : Eqv R (f ≫ g) F) :
    Eqv R g F := fun n => by
  have h : ⇑(pull R (f ≫ g) F n) = pull R f F n ∘ pull R g F n := funext fun x => pull_comp R f g F n x
  have := hfg n
  rw [h] at this
  exact (Function.Bijective.of_comp_iff' (hf n) _).1 this
end LateralTheory.E.CechSigmaProof
