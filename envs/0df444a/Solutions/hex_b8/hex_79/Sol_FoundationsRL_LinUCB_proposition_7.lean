-- Prove2me | solution 1 for FoundationsRL.LinUCB.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:16:31.627141+00:00
-- url     : https://prove2.me/submissions/51a63be6-a71e-4201-9dc1-a81aed71fc42

import Mathlib
import Definitions.hex_cc.hex_0b.Def_FoundationsRL_LinUCB_regret
import Definitions.hex_4b.hex_f7.Def_FoundationsRL_LinUCB_linearClass
import Definitions.hex_f8.hex_c7.Def_FoundationsRL_LinUCB_IsLinUCB
import Definitions.hex_82.hex_89.Def_FoundationsRL_LinUCB_LinearSetting
import Theorems.hex_cb.hex_f7.Thm_FoundationsRL_LinUCB_confidence_ellipsoid_finite
import Theorems.hex_76.hex_1a.Thm_FoundationsRL_LinUCB_confidence_ellipsoid_net
import Theorems.hex_2a.hex_ab.Thm_FoundationsRL_LinUCB_regret_le_sum_elliptic_widths
import Theorems.hex_aa.hex_af.Thm_FoundationsRL_LinUCB_elliptic_potential_lemma

open MeasureTheory ProbabilityTheory Matrix FoundationsRL.LinUCB

universe u v w

theorem X10Main.path_bound {Ω X Act : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [MeasurableSpace Act] (P : Measure Ω) [IsProbabilityMeasure P]
    (Mstar : Kernel (X × Act) ℝ) [IsMarkovKernel Mstar] {d : ℕ}
    (Θ : Set (Fin d → ℝ)) (ϕ : X → Act → Fin d → ℝ) (θstar : Fin d → ℝ)
    (hset : LinearSetting Mstar Θ ϕ θstar) (hd : 0 < d)
    (β : ℝ) (hβ : 0 ≤ β) (T : ℕ) (R : ContextualBanditRun P Mstar)
    (thetaHat : ℕ → Ω → Fin d → ℝ) (hrun : IsLinUCB Θ ϕ β T R thetaHat) (ω : Ω)
    (hconf : ∀ t < T,
      ellipNormSq (designMatrix ϕ R t ω) (θstar - thetaHat t ω) ≤ 16 * β + 4) :
    regret R T ω ≤ 2 * Real.sqrt ((16 * β + 4) * T * (2 * d * Real.log (1 + T / d))) := by
  have h := regret_le_sum_elliptic_widths P Mstar Θ ϕ θstar hset β hβ T R thetaHat hrun ω hconf
  have hepl := elliptic_potential_lemma hd T (fun t => ϕ (R.x t ω) (R.act t ω))
    (fun t _ => hset.feature_ball _ _)
  have heq : ∀ t, designMatrix ϕ R t ω = 1 + ∑ s ∈ Finset.range t,
      vecMulVec (ϕ (R.x s ω) (R.act s ω)) (ϕ (R.x s ω) (R.act s ω)) := fun t => by
    unfold designMatrix; rw [add_comm]
  simp only [heq] at h
  refine h.1.trans (h.2.trans ?_)
  gcongr

theorem solution : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    (∀ {Ω : Type u} {X : Type v} {Act : Type w} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
      [MeasurableSpace Act] (P : Measure Ω) [IsProbabilityMeasure P]
      (Mstar : Kernel (X × Act) ℝ) [IsMarkovKernel Mstar] {d : ℕ}
      (Θ : Set (Fin d → ℝ)) (ϕ : X → Act → Fin d → ℝ) (θstar : Fin d → ℝ),
      LinearSetting Mstar Θ ϕ θstar → 0 < d → (linearClass Θ ϕ).Finite →
      ∀ (T : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (β : ℝ), β = 8 * Real.log ((linearClass Θ ϕ).ncard / δ) →
      ∀ (R : ContextualBanditRun P Mstar) (thetaHat : ℕ → Ω → Fin d → ℝ),
        IsLinUCB Θ ϕ β T R thetaHat →
        P {ω | C * Real.sqrt ((1 + β) * d * T * Real.log (1 + T / d)) < regret R T ω} ≤
          ENNReal.ofReal δ) ∧
    (∀ {Ω : Type u} {X : Type v} {Act : Type w} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
      [MeasurableSpace Act] (P : Measure Ω) [IsProbabilityMeasure P]
      (Mstar : Kernel (X × Act) ℝ) [IsMarkovKernel Mstar] {d : ℕ}
      (Θ : Set (Fin d → ℝ)) (ϕ : X → Act → Fin d → ℝ) (θstar : Fin d → ℝ),
      LinearSetting Mstar Θ ϕ θstar → 0 < d →
      ∀ (T : ℕ) (δ : ℝ), 2 ≤ T → 0 < δ → δ < 1 → Real.log (1 / δ) ≤ d * Real.log T →
      ∀ (β : ℝ), β = c * d * Real.log T →
      ∀ (R : ContextualBanditRun P Mstar) (thetaHat : ℕ → Ω → Fin d → ℝ),
        IsLinUCB Θ ϕ β T R thetaHat →
        P {ω | C * d * Real.sqrt T * Real.log T < regret R T ω} ≤ ENNReal.ofReal δ) := by
  obtain ⟨c, hc, hnet⟩ := confidence_ellipsoid_net.{u, v, w}
  refine ⟨12 + 4 * Real.sqrt (16 * c + 6), c, by positivity, hc, ?_, ?_⟩
  · intro Ω X Act mΩ _ _ P _ Mstar _ d Θ ϕ θstar hset hd hfin T δ hδ0 hδ1 β hβ R thetaHat hrun
    have hcard : 1 ≤ ((linearClass Θ ϕ).ncard : ℝ) := by
      have : 0 < (linearClass Θ ϕ).ncard :=
        (Set.ncard_pos hfin).2 ⟨_, Set.mem_image_of_mem _ hset.star_mem⟩
      exact_mod_cast this
    have hβ0 : 0 ≤ β := by
      rw [hβ]
      have : 1 ≤ ((linearClass Θ ϕ).ncard : ℝ) / δ := by
        rw [le_div_iff₀ hδ0]; linarith
      have := Real.log_nonneg this
      linarith
    refine le_trans (measure_mono ?_) (confidence_ellipsoid_finite P Mstar Θ ϕ θstar hset hfin
      T δ hδ0 hδ1 β hβ R thetaHat hrun)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hno
    push Not at hno
    have hconf : ∀ t < T,
        ellipNormSq (designMatrix ϕ R t ω) (θstar - thetaHat t ω) ≤ 16 * β + 4 := by
      intro t ht
      have h2 := (hno t ht).2 θstar hset.star_mem (by simp [ellipNormSq]; linarith)
      exact h2
    have hp := X10Main.path_bound P Mstar Θ ϕ θstar hset hd β hβ0 T R thetaHat hrun ω hconf
    have hL : 0 ≤ Real.log (1 + (T : ℝ) / d) := Real.log_nonneg (by
      have : 0 ≤ (T : ℝ) / d := by positivity
      linarith)
    have key : 2 * Real.sqrt ((16 * β + 4) * T * (2 * d * Real.log (1 + T / d))) ≤
        (12 + 4 * Real.sqrt (16 * c + 6)) *
          Real.sqrt ((1 + β) * d * T * Real.log (1 + T / d)) := by
      have hX : 0 ≤ (1 + β) * d * T * Real.log (1 + T / d) := by positivity
      have h1 : (16 * β + 4) * T * (2 * d * Real.log (1 + T / d)) ≤
          32 * ((1 + β) * d * T * Real.log (1 + T / d)) := by
        have : (16 * β + 4) ≤ 16 * (1 + β) := by linarith
        have hTL : 0 ≤ (T : ℝ) * (2 * d * Real.log (1 + T / d)) := by positivity
        nlinarith
      have h2 : Real.sqrt ((16 * β + 4) * T * (2 * d * Real.log (1 + T / d))) ≤
          Real.sqrt 32 * Real.sqrt ((1 + β) * d * T * Real.log (1 + T / d)) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt h1
      have h32 : Real.sqrt 32 ≤ 6 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hs : 0 ≤ Real.sqrt ((1 + β) * d * T * Real.log (1 + T / d)) := Real.sqrt_nonneg _
      have h4 : 0 ≤ 4 * Real.sqrt (16 * c + 6) := by positivity
      nlinarith
    linarith
  · intro Ω X Act mΩ _ _ P _ Mstar _ d Θ ϕ θstar hset hd T δ hT hδ0 hδ1 hδT β hβ R thetaHat hrun
    refine le_trans (measure_mono ?_) (hnet P Mstar Θ ϕ θstar hset hd T δ hT hδ0 hδ1 hδT β hβ
      R thetaHat hrun)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hno
    push Not at hno
    have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT)
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hβ0 : 0 ≤ β := by rw [hβ]; have : 0 ≤ Real.log T := by linarith
                           positivity
    have hp := X10Main.path_bound P Mstar Θ ϕ θstar hset hd β hβ0 T R thetaHat hrun ω hno
    have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
    have hL : Real.log (1 + (T : ℝ) / d) ≤ 2 * Real.log T := by
      rw [← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by positivity)
      have : (T : ℝ) / d ≤ T := div_le_self (by positivity) hdR
      have h5 : (T : ℝ) ^ (2 : ℝ) = T * T := by rw [Real.rpow_two, sq]
      have h6 : (T : ℝ) * T ≥ 2 * T := by nlinarith
      rw [h5]; linarith
    have hL0 : 0 ≤ Real.log (1 + (T : ℝ) / d) := Real.log_nonneg (by
      have : 0 ≤ (T : ℝ) / d := by positivity
      linarith)
    have hlT0 : 0 < Real.log T := by linarith
    have h16 : 16 * β + 4 ≤ (16 * c + 6) * d * Real.log T := by
      rw [hβ]
      have : (4 : ℝ) ≤ 6 * d * Real.log T := by nlinarith
      nlinarith
    have hinner : (16 * β + 4) * T * (2 * d * Real.log (1 + T / d)) ≤
        (4 * (16 * c + 6)) * ((d * Real.sqrt T * Real.log T) ^ 2) := by
      have hsT : Real.sqrt (T : ℝ) ^ 2 = T := Real.sq_sqrt (by positivity)
      have e : (4 * (16 * c + 6)) * ((d * Real.sqrt T * Real.log T) ^ 2) =
          ((16 * c + 6) * d * Real.log T) * T * (2 * d * (2 * Real.log T)) := by
        rw [mul_pow, mul_pow, hsT]; ring
      rw [e]
      have hA : 0 ≤ 16 * β + 4 := by linarith
      have hB : 0 ≤ (T : ℝ) * (2 * d * Real.log (1 + T / d)) := by positivity
      have h3 : (T : ℝ) * (2 * d * Real.log (1 + T / d)) ≤ T * (2 * d * (2 * Real.log T)) := by
        gcongr
      calc (16 * β + 4) * T * (2 * d * Real.log (1 + T / d))
          = (16 * β + 4) * (T * (2 * d * Real.log (1 + T / d))) := by ring
        _ ≤ ((16 * c + 6) * d * Real.log T) * (T * (2 * d * (2 * Real.log T))) :=
          mul_le_mul h16 h3 hB (by positivity)
        _ = _ := by ring
    have hsq : Real.sqrt ((16 * β + 4) * T * (2 * d * Real.log (1 + T / d))) ≤
        Real.sqrt (4 * (16 * c + 6)) * (d * Real.sqrt T * Real.log T) := by
      calc _ ≤ Real.sqrt ((4 * (16 * c + 6)) * ((d * Real.sqrt T * Real.log T) ^ 2)) :=
            Real.sqrt_le_sqrt hinner
        _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h4 : Real.sqrt (4 * (16 * c + 6)) = 2 * Real.sqrt (16 * c + 6) := by
      rw [Real.sqrt_mul (by norm_num)]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4] at hsq
    have hY : 0 ≤ d * Real.sqrt T * Real.log T := by positivity
    have : 2 * Real.sqrt ((16 * β + 4) * T * (2 * d * Real.log (1 + T / d))) ≤
        (12 + 4 * Real.sqrt (16 * c + 6)) * d * Real.sqrt T * Real.log T := by
      nlinarith
    linarith
