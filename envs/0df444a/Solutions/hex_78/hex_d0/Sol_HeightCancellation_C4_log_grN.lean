-- Prove2me | solution 1 for HeightCancellation.C4.log_grN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:05:40.002851+00:00
-- url     : https://prove2.me/submissions/4b59e3e6-840f-4502-b330-4d89bf143e9b

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
import Theorems.hex_8a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_leadMinor_pos_of_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder
namespace HeightCancellation.C4
theorem _root_.solution {r : ℕ} {Γ : Matrix (Fin r) (Fin r) ℂ} (hΓ : Γ.PosDef) {k : ℕ} (hk : k < r) :
    0 < grN Γ k ∧ Real.log (grN Γ k) =
      (1 / 2) * Real.log (leadMinor Γ (k + 1)) - (1 / 2) * Real.log (leadMinor Γ k) := by
  have a := leadMinor_pos_of_posDef hΓ (s := k + 1) hk
  have b := leadMinor_pos_of_posDef hΓ (s := k) hk.le
  unfold grN
  refine ⟨Real.sqrt_pos.2 (div_pos a b), ?_⟩
  rw [Real.log_sqrt (div_pos a b).le, Real.log_div a.ne' b.ne']
  ring
end HeightCancellation.C4
