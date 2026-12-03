-- Prove2me | solution 1 for GlobalTheory.K5.TorsionDiff.exists_inv_zS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:59:18.831718+00:00
-- url     : https://prove2.me/submissions/dbf4b0c7-92b1-4ac7-8864-7ffe004c4742

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOfSmulMkEqZero
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PSqSmulKaehlerMemSpan
import Definitions.hex_ee.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDOfPowEq
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionKaehlerSpanDlogIndep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TorsionDiff
namespace GlobalTheory.K5.TorsionDiff
theorem _root_.solution {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
    (T : Tower p Ω) (n : ℕ) : ∃ zi, zS T n * zi = 1 := by
  have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  refine ⟨zS T n ^ (p ^ n - 1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel hpos]
  exact Subtype.ext (T.prim n).pow_eq_one
end GlobalTheory.K5.TorsionDiff
