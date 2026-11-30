-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.ra_torusS_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:13.066417+00:00
-- url     : https://prove2.me/submissions/d0c60eba-1bae-4328-9d33-7d6797a087a8

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Theorems.hex_5a.hex_db.Thm_CrystallineSemistableComparison_Pb_ra_tpow_add
import Theorems.hex_8a.hex_4d.Thm_CrystallineSemistableComparison_Pb_ra_tpow_zero
import Theorems.hex_f7.hex_a6.Thm_CrystallineSemistableComparison_Pb_ra_expS_add
import Theorems.hex_5c.hex_05.Thm_CrystallineSemistableComparison_Pb_ra_zero_mem_expS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (S : Finset (Fin (n + 2))) :
    ∀ x ∈ torusS K t S, x ∈ Submodule.span K (tpow t '' expS S) := by
  intro x hx
  have hx' : x ∈ Subalgebra.toSubmodule (torusS K t S) := hx
  rw [torusS, Algebra.adjoin_eq_span] at hx'
  refine Submodule.span_mono (fun y hy => ?_) hx'
  induction hy using Submonoid.closure_induction with
  | mem y hy => exact hy
  | one => exact ⟨0, ra_zero_mem_expS S, ra_tpow_zero t⟩
  | mul y z _ _ hy hz =>
    obtain ⟨m, hm, rfl⟩ := hy
    obtain ⟨m', hm', rfl⟩ := hz
    exact ⟨m + m', ra_expS_add S m m' hm hm', ra_tpow_add t m m'⟩
end CrystallineSemistableComparison.Pb
