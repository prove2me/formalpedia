-- Prove2me | solution 1 for GlobalTheory.K5.Rel.IsGen.tau_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:17:03.33522+00:00
-- url     : https://prove2.me/submissions/db762ed7-a431-4970-aa8c-a1798cf227e0

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_ec.hex_45.Thm_GlobalTheory_K5_Basic_mem_gms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Rel
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {T : Tower p Ω} {m s : ℕ} {τ γ : Gal p Ω}
namespace GlobalTheory.K5.Rel
namespace IsGen
theorem _root_.solution (h : IsGen T m s τ γ) : τ ∈ Gms T m s :=
  (Basic.mem_gms T m s τ).2 ⟨h.1 m, by rw [h.2.1, (T.prim s).pow_eq_one, one_mul]⟩
end IsGen
end GlobalTheory.K5.Rel
