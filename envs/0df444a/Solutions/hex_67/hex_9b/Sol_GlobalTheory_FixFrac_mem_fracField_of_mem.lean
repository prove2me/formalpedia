-- Prove2me | solution 1 for GlobalTheory.FixFrac.mem_fracField_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:30:30.9122+00:00
-- url     : https://prove2.me/submissions/48847d97-89d6-4af3-b170-89d5181f5b38

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisFixedEqDivLevelElements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
noncomputable section
open GlobalTheory GlobalTheory.FixFrac
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.FixFrac
theorem _root_.solution (T : Tower p Ω) {m : ℕ} {a : Ω} (ha : a ∈ Lev T m) :
    a ∈ fracField T :=
  ⟨m, a, ha, 1, one_mem _, one_ne_zero, (div_one a).symm⟩
end GlobalTheory.FixFrac
