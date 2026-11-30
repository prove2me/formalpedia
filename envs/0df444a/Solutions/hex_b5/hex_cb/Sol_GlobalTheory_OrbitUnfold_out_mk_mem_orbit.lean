-- Prove2me | solution 1 for GlobalTheory.OrbitUnfold.out_mk_mem_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:48:46.616969+00:00
-- url     : https://prove2.me/submissions/7c5f8c79-8ed2-4993-82b4-7886595bed81

import Mathlib
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsEqFinsumConjClasses
import Definitions.hex_b9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumsOverConjugacyClasses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open GlobalTheory GlobalTheory.OrbitUnfold
variable {G Y Y' : Type} [Group G] [MulAction G Y] [MulAction G Y']
namespace GlobalTheory.OrbitUnfold
theorem _root_.solution (x : Y) :
    Quotient.out (Quotient.mk (orbitRel G Y) x) ∈ orbit G x :=
  orbitRel_apply.mp (Quotient.mk_out (s := orbitRel G Y) x)
end GlobalTheory.OrbitUnfold
