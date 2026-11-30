-- Prove2me | solution 1 for GlobalTheory.K5.Rel.Hinf_le_Gms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:08:31.305482+00:00
-- url     : https://prove2.me/submissions/437528dc-6362-4c29-ac19-0e946cf9e4f9

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_ec.hex_45.Thm_GlobalTheory_K5_Basic_mem_gms
import Theorems.hex_0d.hex_7f.Thm_GlobalTheory_KumDlog_mem_Hinf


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
theorem _root_.solution (T : Tower p Ω) (m s : ℕ) : Hinf T ≤ Gms T m s := fun g hg =>
  (Basic.mem_gms T m s g).2 ⟨(mem_Hinf.1 hg m).1, (mem_Hinf.1 hg s).2⟩
end GlobalTheory.K5.Rel
