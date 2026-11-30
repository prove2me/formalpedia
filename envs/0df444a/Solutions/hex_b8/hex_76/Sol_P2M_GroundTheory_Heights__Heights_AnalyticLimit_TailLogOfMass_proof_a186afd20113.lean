-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_proof_a186afd20113
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:34:30.951955+00:00
-- url     : https://prove2.me/submissions/3e6b1b45-a898-4256-a3f4-06713123028d

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
import Theorems.hex_0b.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_logTail_dens_aesm_76a5d95594e3
import Theorems.hex_88.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_logTail_le_0ea43e26f57b
import Theorems.hex_6f.hex_98.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_lintegral_target_le_72a102d0afa1
import Theorems.hex_5c.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_nonneg_on_2ac9d683282f
import Theorems.hex_b5.hex_41.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_mInt_nonneg_of_d53038445347
import Theorems.hex_92.hex_19.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_eq_mInt_4667187761f2
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open TailLogOfMass
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace TailLogOfMass
theorem _root_.solution : TailLogOfMass.Statement := by
  intro X _ _ _ D A Yo r th u hYo hr hre hth hu hnn CE hT
  have he := Real.exp_pos 1
  have hoffT : ∀ R : ℝ, ∀ x, x ∉ Yo → (tail Yo r R).indicator (fun x => Real.log (r x)) x = 0 :=
    fun R x hx => indicator_of_notMem (fun h => hx h.1) _
  have hCE : 0 ≤ CE := by
    have h1 := (hT _ le_rfl).2
    have h0 := mInt_nonneg_of hYo hth hu hnn ((tail Yo r (Real.exp 1)).indicator 1)
      (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
      (fun x hx => indicator_of_notMem (fun h => hx h.1) _)
    rw [Real.log_exp, one_pow, mul_one] at h1
    by_contra hneg
    have : CE / Real.exp 1 < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hneg) he
    linarith
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le he hR
  have hL : 0 ≤ Real.log R := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h0 : ∀ x, 0 ≤ (tail Yo r R).indicator (fun x => Real.log (r x)) x := by
    intro x
    by_cases hx : x ∈ tail Yo r R
    · rw [indicator_of_mem hx]
      exact Real.log_nonneg (by linarith [hx.2, Real.add_one_le_exp (1 : ℝ)])
    · rw [indicator_of_notMem hx]
  have hmeas := logTail_dens_aesm (A := A) (th := th) (u := u) hYo hr hre (hT _ le_rfl).1 R hRpos
  have hfin := sum_lintegral_logTail_le hYo hth hu hnn hCE hT R hR
  have hb : 0 ≤ shellConst D * CE * Real.log R ^ (D + 1) / R :=
    div_nonneg (mul_nonneg (mul_nonneg (tsum_nonneg fun k => by positivity) hCE)
      (pow_nonneg hL _)) hRpos.le
  have hI : MIntegrable A (fun i => potForm th (u i)) ((tail Yo r R).indicator fun x => Real.log (r x)) := by
    intro j K hK hKc
    have hnnK : 0 ≤ᵐ[volume.restrict K] fun y =>
        (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y :=
      ae_restrict_of_forall_mem hKc.measurableSet fun y hy => by
        by_cases hx : (A.chart j).symm y ∈ Yo
        · exact mul_nonneg (h0 _) (locDens_nonneg_on hYo hth hu hnn j (hK hy) hx)
        · beta_reduce
          rw [hoffT R _ hx, zero_mul]
          exact le_rfl
    refine ⟨(hmeas j).mono_set hK, (hasFiniteIntegral_iff_ofReal hnnK).2 ?_⟩
    exact lt_of_le_of_lt ((lintegral_mono_set hK).trans
      ((lintegral_target_le hYo hth hu hnn (ReciprocityTheory.AnForm.M.existsPartition A).some _ h0 (hoffT R) j (hmeas j).aemeasurable).trans hfin))
      ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  have hS := sum_lintegral_eq_mInt hYo hth hu hnn _ h0 (hoffT R) hI
  rw [hS] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 hfin
end TailLogOfMass
end GroundTheory.Heights₂.Heights.AnalyticLimit
