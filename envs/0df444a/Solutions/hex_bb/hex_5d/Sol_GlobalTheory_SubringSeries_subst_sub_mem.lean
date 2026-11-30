-- Prove2me | solution 1 for GlobalTheory.SubringSeries.subst_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:21:47.921537+00:00
-- url     : https://prove2.me/submissions/03c471fb-eb1c-4a9f-a56d-08b774466f29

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
theorem _root_.solution {ι : Type} {a b : ι → MvPowerSeries κ K} (ha : HasSubst a) (hb : HasSubst b)
    (E : MvPowerSeries ι K) (c : K)
    (h : ∀ d : ι →₀ ℕ, C (c * coeff d E) * ((d.prod fun s e => a s ^ e) - d.prod fun s e => b s ^ e) ∈ intS A κ) :
    C c * (subst a E - subst b E) ∈ intS A κ := by
  intro n
  rw [coeff_C_mul, map_sub, coeff_subst ha, coeff_subst hb,
    ← finsum_sub_distrib (coeff_subst_finite ha E n) (coeff_subst_finite hb E n), mul_finsum]
  refine finsum_mem' fun d => ?_
  have := h d n
  rw [coeff_C_mul, map_sub] at this
  simpa [mul_sub, mul_assoc] using this
end GlobalTheory.SubringSeries
