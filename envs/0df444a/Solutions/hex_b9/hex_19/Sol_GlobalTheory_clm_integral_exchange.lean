-- Prove2me | solution 1 for GlobalTheory.clm_integral_exchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:13:18.91435+00:00
-- url     : https://prove2.me/submissions/59f27cf6-0868-49e9-8619-fa1c07423a36

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
import Theorems.hex_33.hex_6b.Thm_GlobalTheory_schwartzJet_apply
import Theorems.hex_99.hex_bd.Thm_GlobalTheory_norm_schwartzJet_le
import Theorems.hex_df.hex_d2.Thm_GlobalTheory_continuous_schwartzJet
import Theorems.hex_d5.hex_bf.Thm_GlobalTheory_exists_jet_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure W) (T : SchwartzMap V ℂ →L[ℂ] ℂ) (Φ : W → SchwartzMap V ℂ) (hΦc : Continuous Φ)
    (hΦ : ∀ k n : ℕ, ∃ C : ℝ, ∀ w x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Φ w) x‖ ≤ C * (1 + ‖w‖) ^ n)
    (φ : W → ℂ) (hφm : AEStronglyMeasurable φ μ) (hφ : ∀ n : ℕ, Integrable (fun w => (1 + ‖w‖) ^ n * ‖φ w‖) μ)
    (h : SchwartzMap V ℂ) (hh : ∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n h x = ∫ w, φ w • iteratedFDeriv ℝ n (Φ w) x ∂μ) :
    T h = ∫ w, φ w * T (Φ w) ∂μ := by
  obtain ⟨K, N, L, hL⟩ := exists_jet_factor T
  haveI : ProperSpace W := FiniteDimensional.proper_real W
  haveI : SecondCountableTopology W := secondCountable_of_proper
  haveI : SecondCountableTopologyEither W (SchwartzJetSpace V N) := ⟨Or.inl ‹_›⟩
  choose C hC using hΦ
  set ι := schwartzJet (V := V) K N
  set B : ℝ := ∑ m ∈ Finset.Iic (K, N), |C m.1 m.2|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hjet : ∀ w, ‖ι (Φ w)‖ ≤ 2 ^ K * B * (1 + ‖w‖) ^ N := by
    intro w
    have h1w : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
    refine (norm_schwartzJet_le K N (Φ w)).trans ?_
    rw [mul_assoc]
    gcongr
    refine Seminorm.finset_sup_apply_le (by positivity) fun m hm => ?_
    refine SchwartzMap.seminorm_le_bound ℂ m.1 m.2 (Φ w) (by positivity) fun x => ?_
    refine (hC m.1 m.2 w x).trans ?_
    have hm2 : m.2 ≤ N := (Finset.mem_Iic.1 hm).2
    calc C m.1 m.2 * (1 + ‖w‖) ^ m.2 ≤ |C m.1 m.2| * (1 + ‖w‖) ^ N :=
          mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1w hm2) (by positivity) (abs_nonneg _)
      _ ≤ B * (1 + ‖w‖) ^ N := by
          gcongr
          exact Finset.single_le_sum (f := fun m : ℕ × ℕ => |C m.1 m.2|) (fun _ _ => abs_nonneg _) hm
  have hιc : Continuous fun w => ι (Φ w) := (continuous_schwartzJet K N).comp hΦc
  set F : W → SchwartzJetSpace V N := fun w => φ w • ι (Φ w) with hF
  have hFint : Integrable F μ := by
    refine Integrable.mono' ((hφ N).const_mul (2 ^ K * B)) (hφm.smul hιc.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun w => ?_
    simp only [hF, norm_smul]
    calc ‖φ w‖ * ‖ι (Φ w)‖ ≤ ‖φ w‖ * (2 ^ K * B * (1 + ‖w‖) ^ N) := by gcongr; exact hjet w
      _ = 2 ^ K * B * ((1 + ‖w‖) ^ N * ‖φ w‖) := by ring
  have hI : ι h = ∫ w, F w ∂μ := by
    funext n
    ext x : 1
    let ev := (BoundedContinuousFunction.evalCLM ℂ x).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun n : Fin (N + 1) => BoundedContinuousFunction V
        (ContinuousMultilinearMap ℝ (fun _ : Fin (n : ℕ) => V) ℂ)) n)
    have hev : ∀ y : SchwartzJetSpace V N, ev y = y n x := fun y => rfl
    rw [show ((∫ w, F w ∂μ) n) x = ev (∫ w, F w ∂μ) from rfl,
      ← ContinuousLinearMap.integral_comp_comm ev hFint]
    simp only [hev, hF, schwartzJet_apply, ι, Pi.smul_apply, BoundedContinuousFunction.coe_smul]
    rw [hh, ← integral_smul]
    congr 1
    funext w
    exact smul_comm _ _ _
  rw [hL h, hI, ← ContinuousLinearMap.integral_comp_comm L hFint]
  congr 1
  funext w
  simp only [hF, map_smul, smul_eq_mul, hL]
end GlobalTheory
