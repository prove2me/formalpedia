-- Prove2me | solution 1 for GlobalTheory.SubringSeries.psubst_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:25:00.274879+00:00
-- url     : https://prove2.me/submissions/e224b652-fee4-46fb-b985-b761def0c159

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_2d.hex_05.Thm_P2M_GlobalTheory_SubringSeries_finsum_mem__7f0383285be5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution {a : MvPowerSeries κ K} (ha : PowerSeries.HasSubst a) (hA : a ∈ intS A κ)
    {f : PowerSeries K} (hf : ∀ n, PowerSeries.coeff n f ∈ A) : f.subst a ∈ intS A κ := by
  intro n
  rw [PowerSeries.coeff_subst ha]
  refine finsum_mem' fun d => ?_
  rw [smul_eq_mul]
  exact A.mul_mem (hf d) (((intS A κ).pow_mem hA _) n)
end GlobalTheory.SubringSeries
