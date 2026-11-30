-- Prove2me | solution 1 for GlobalTheory.K5.Rel.FixI_Gms_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:08:43.61387+00:00
-- url     : https://prove2.me/submissions/5994ee24-51c9-4f22-b3e1-98a4782dd710

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_7c.hex_08.Thm_GlobalTheory_K5_Rel_Hinf_le_Gms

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
theorem _root_.solution (T : Tower p Ω) (m s : ℕ) : FixI (Gms T m s) ≤ FixI (Hinf T) :=
  fun _ hx => ⟨hx.1, fun g hg => hx.2 g (Hinf_le_Gms T m s hg)⟩
end GlobalTheory.K5.Rel
