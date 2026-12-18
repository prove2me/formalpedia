-- Prove2me | solution 1 for LocationPrivacy.proposition_1_ips_recovers_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:08:34.255956+00:00
-- url     : https://prove2.me/submissions/ec843c54-aac6-485f-b1d7-bfd1b94f9129

import Mathlib
import Definitions.hex_8d.hex_2a.Def_LocationPrivacy_DecisionProblem
import Definitions.hex_61.hex_ff.Def_LocationPrivacy_LoggingModel
import Theorems.hex_9a.hex_59.Thm_LocationPrivacy_step_7
import Theorems.hex_de.hex_1a.Thm_LocationPrivacy_eq2_attainment

open MeasureTheory ProbabilityTheory Filter Topology
open LocationPrivacy

theorem solution {S 𝒳 Ω A : Type*} [MeasurableSpace S]
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A]
    (P : Measure S) (X : ℕ → S → 𝒳) (W : ℕ → S → Ω) (Act : ℕ → S → A) (Yp : ℕ → S → A → ℝ)
    (πD : Kernel 𝒳 A) (c : A → Ω → ℝ) (v : A → ℝ) (q : Kernel 𝒳 Ω) (π : 𝒳 → A)
    (hdgp : IsLoggingDGP P X W Act Yp πD c) (hv : ∀ a, 0 ≤ v a)
    (hq : IsPosterior (jointLaw P X W) q) (hπ : Measurable π)
    (h_overlap : Overlap πD π) (h_unconf : Unconfounded P X Act Yp)
    (h_opt : OptimalUnderX (jointLaw P X W) q (clickReward v c) π)
    (h_type : ClickMeanThroughType P X W Yp v c) :
    (∀ N : ℕ, 0 < N →
        Integrable (ipsEstimator π πD v X Act Yp N) P ∧
          ∫ s, ipsEstimator π πD v X Act Yp N s ∂P = valueOfInfo (jointLaw P X W) (clickReward v c)) ∧
      TendstoInMeasure P (fun N => ipsEstimator π πD v X Act Yp N) atTop
        (fun _ => valueOfInfo (jointLaw P X W) (clickReward v c)) := by
  have := hdgp.isProb
  -- Step 7: unbiasedness and a.s. convergence to the policy's own value
  obtain ⟨h7mean, h7ae⟩ := step_7 P X W Act Yp πD c v π hdgp hv hπ h_overlap h_unconf h_type
  -- the decision problem is well posed
  have hX := hdgp.measurable_X 0
  have hW := hdgp.measurable_W 0
  have hdp : IsDecisionProblem (jointLaw P X W) (clickReward v c) := by
    refine ⟨Measure.isProbabilityMeasure_map (hX.prodMk hW).aemeasurable, fun a => ⟨?_, ?_⟩⟩
    · exact (hdgp.click a).1.const_mul (v a)
    · have hci : Integrable (fun s => c a (W 0 s)) P :=
        integrable_condExp.congr (hdgp.click a).2.symm
      have hgm : Measurable (fun z : 𝒳 × Ω => clickReward v c a z.2) :=
        ((hdgp.click a).1.const_mul (v a)).comp measurable_snd
      unfold jointLaw
      rw [integrable_map_measure hgm.aestronglyMeasurable (hX.prodMk hW).aemeasurable]
      exact hci.const_mul (v a)
  -- Step 8: optimality under X gives V(π) = V_X (attainment of Eq. (2))
  letI : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have hVX : value (jointLaw P X W) (clickReward v c) π = valueOfInfo (jointLaw P X W) (clickReward v c) :=
    (eq2_attainment (jointLaw P X W) (clickReward v c) q hdp hq).2.2.2 π hπ h_opt
  have h1 : ∀ N : ℕ, 0 < N →
      Integrable (ipsEstimator π πD v X Act Yp N) P ∧
        ∫ s, ipsEstimator π πD v X Act Yp N s ∂P = valueOfInfo (jointLaw P X W) (clickReward v c) := by
    intro N hN
    obtain ⟨hi, he⟩ := h7mean N hN
    exact ⟨hi, he.trans hVX⟩
  refine ⟨h1, ?_⟩
  refine tendstoInMeasure_of_tendsto_ae (fun N => ?_) ?_
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : ipsEstimator π πD v X Act Yp 0 = fun _ => 0 := by
        funext s; simp [ipsEstimator]
      rw [this]; exact aestronglyMeasurable_const
    · exact (h1 N hN).1.aestronglyMeasurable
  · filter_upwards [h7ae] with s hs
    rw [← hVX]; exact hs
