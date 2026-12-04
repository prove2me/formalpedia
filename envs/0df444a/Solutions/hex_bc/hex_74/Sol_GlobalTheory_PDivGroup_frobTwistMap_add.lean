-- Prove2me | solution 1 for GlobalTheory.PDivGroup.frobTwistMap_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:34:50.693392+00:00
-- url     : https://prove2.me/submissions/8e94e0ee-196e-4cfa-acdc-983f32949060

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Theorems.hex_f0.hex_16.Thm_GlobalTheory_PDivGroup_baseChangeMap_add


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
theorem _root_.solution (f g : G ⟶ H) :
    frobTwistMap h (f + g) = frobTwistMap h f + frobTwistMap h g :=
  letI := (frobRing h).toAlgebra
  baseChangeMap_add R f g
end GlobalTheory.PDivGroup
