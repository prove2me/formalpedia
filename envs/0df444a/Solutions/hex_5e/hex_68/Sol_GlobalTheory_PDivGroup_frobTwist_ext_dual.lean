-- Prove2me | solution 1 for GlobalTheory.PDivGroup.frobTwist_ext_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:44:55.065499+00:00
-- url     : https://prove2.me/submissions/c041d28e-5752-4d29-8640-314ed9df7ee5

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Theorems.hex_b7.hex_8b.Thm_GlobalTheory_PDivGroup_baseChange_ext_dual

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
theorem _root_.solution (n : ℕ) {x y : (frobTwist h G).A n}
    (e : ∀ χ : CartierDual R (G.A n),
      ((frobTwistDual h G).hom.app n ((frobProj h G.dual).app n χ)).ofConv x =
      ((frobTwistDual h G).hom.app n ((frobProj h G.dual).app n χ)).ofConv y) : x = y :=
  letI := (frobRing h).toAlgebra
  baseChange_ext_dual (O' := R) n e
end GlobalTheory.PDivGroup
