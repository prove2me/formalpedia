-- Prove2me | solution 1 for GlobalTheory.PDivGroup.frobTwistDual_verschiebung
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:01:16.289016+00:00
-- url     : https://prove2.me/submissions/90f9c3ac-85b8-4a1b-a57e-40d964725508

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] (h : (p : R) = 0)
  (G : PDivGroup p R) {H K : PDivGroup p R}
variable {G}
namespace GlobalTheory.PDivGroup
theorem _root_.solution (n : ℕ) (χ : CartierDual R (G.A n)) (a : G.A n) :
    ((frobTwistDual h G).hom.app n ((frobProj h G.dual).app n χ)).ofConv
      ((verschiebung h G).app n a) = (χ ^ p) a := by
  refine (CartierDual.apply_bidual_symm _ _).trans ?_
  change ((relFrob h G.dual).app n (((frobTwistDual h G).inv ≫ (frobTwistDual h G).hom).app n
    ((frobProj h G.dual).app n χ))).ofConv a = _
  rw [Iso.inv_hom_id]
  exact congrArg (fun φ : CartierDual R (G.A n) => φ a) (relFrob_app_frobProj h (G := G.dual) n χ)
end GlobalTheory.PDivGroup
