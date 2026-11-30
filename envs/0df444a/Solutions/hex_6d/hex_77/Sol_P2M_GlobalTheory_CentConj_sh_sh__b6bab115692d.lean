-- Prove2me | solution 1 for P2M_GlobalTheory_CentConj_sh_sh__b6bab115692d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:55.548334+00:00
-- url     : https://prove2.me/submissions/17d29b86-0be4-4a89-9b93-9b47e7029039

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CentConj
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CentConj
theorem _root_.solution (G : HTGroup p) (x : G.C) : sh G (sh G x) = x := G.star_star x
end GlobalTheory.CentConj
