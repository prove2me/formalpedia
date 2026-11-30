-- Prove2me | solution 1 for UpperTheory.V.KH.TorsLe.log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:48:36.882709+00:00
-- url     : https://prove2.me/submissions/ca259ff8-3103-43cc-8f06-399edbe6ee90

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_c4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Transport
import Definitions.hex_4a.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsStep
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_a8.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_ImageRep
import Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
import Definitions.hex_1b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Imports
import Definitions.hex_9d.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_L1MapDomainLeAndL1FaceDSingleLe
import Definitions.hex_03.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_LogLeExp
import Theorems.hex_b3.hex_d9.Thm_UpperTheory_V_KH_log_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
namespace UpperTheory.V.KH
namespace TorsLe
theorem _root_.solution {M : Type} [AddCommGroup M] {m A s b : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b)
    (h : TorsLe M (bound m A s b)) :
    Real.log (Nat.card (AddCommGroup.torsion M)) ≤
      A * Real.log b + m * A * (s : ℝ) ^ m * Real.log s := by
  rw [← log_bound m A s b hs hb]
  haveI := h.1
  have : 0 < Nat.card (AddCommGroup.torsion M) := Nat.card_pos
  exact Real.log_le_log (by exact_mod_cast this) (by exact_mod_cast h.2)
end TorsLe
end UpperTheory.V.KH
