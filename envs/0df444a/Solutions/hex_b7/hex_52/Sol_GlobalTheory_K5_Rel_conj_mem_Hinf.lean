-- Prove2me | solution 1 for GlobalTheory.K5.Rel.conj_mem_Hinf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:30:50.015484+00:00
-- url     : https://prove2.me/submissions/66bdb48f-e84f-4bf4-9dbb-a4feae278dad

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_4d.hex_c0.Thm_GlobalTheory_K5_Rel_conj_mem_Gn
import Theorems.hex_10.hex_db.Thm_GlobalTheory_KumDlog_Hinf_le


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
theorem _root_.solution (T : Tower p Ω) (g : Gal p Ω) {u : Gal p Ω} (hu : u ∈ Hinf T) :
    g⁻¹ * u * g ∈ Hinf T :=
  Subgroup.mem_iInf.2 fun n => conj_mem_Gn T n g (Hinf_le T n hu)
end GlobalTheory.K5.Rel
