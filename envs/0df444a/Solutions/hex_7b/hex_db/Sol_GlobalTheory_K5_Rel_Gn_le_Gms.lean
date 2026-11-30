-- Prove2me | solution 1 for GlobalTheory.K5.Rel.Gn_le_Gms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:23:59.250982+00:00
-- url     : https://prove2.me/submissions/0c904d95-a747-4e35-8d3c-38d4062bca8f

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_ec.hex_45.Thm_GlobalTheory_K5_Basic_mem_gms
import Theorems.hex_4d.hex_ad.Thm_GlobalTheory_KumDlog_mem_Gn
import Theorems.hex_24.hex_e1.Thm_P2M_GlobalTheory_K5_TraceTower_qq_pow__7f3beeea064a
import Theorems.hex_a0.hex_14.Thm_P2M_GlobalTheory_K5_TraceTower_zeta_pow__1abe62d90eea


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
namespace GlobalTheory.K5.Rel
theorem _root_.solution (T : Tower p Ω) {m s n : ℕ} (hm : m ≤ n) (hs : s ≤ n) : Gn T n ≤ Gms T m s := by
  intro g hg
  refine (Basic.mem_gms T m s g).2 ⟨?_, ?_⟩
  · rw [← TraceTower.zeta_pow' T hm, map_pow, (mem_Gn.1 hg).1]
  · rw [← TraceTower.qq_pow' T hs, map_pow, (mem_Gn.1 hg).2]
end GlobalTheory.K5.Rel
