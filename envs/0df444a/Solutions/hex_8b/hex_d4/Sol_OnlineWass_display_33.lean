-- Prove2me | solution 1 for OnlineWass.display_33
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:42:22.698667+00:00
-- url     : https://prove2.me/submissions/b93c5a97-3cc7-40ff-b5c8-0d8957bd3b2a

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_d7.hex_52.Def_OnlineWass_IsFluidPlan
import Definitions.hex_d8.hex_3f.Def_OnlineWass_igd
import Theorems.hex_c9.hex_00.Thm_OnlineWass_lemma_4
import Theorems.hex_98.hex_ef.Thm_OnlineWass_regret_wellDefined

open MeasureTheory

namespace OnlineWassPortDisp33

open OnlineWass

private lemma price_add_step_ge {k m T : ℕ} {Θ : Type*}
    (M : Model k m Θ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (γ : Fin T → Fin m → ℝ) (H : Fin T → Θ) (s : ℕ) (hs : s ≤ T) (i : Fin m) :
    (1 / √(T : ℝ)) * ∑ j : Fin T,
        (if (j : ℕ) < s then M.g (virtualAction M sel γ H j) (H j) i - γ j i else 0) ≤
      price M sel γ H s i := by
  induction s with
  | zero => simp [price]
  | succ s ih =>
    have hs_lt : s < T := hs
    have hih := ih (Nat.le_of_lt hs_lt)
    have hsplit :
        ∑ j : Fin T, (if (j : ℕ) < s + 1 then M.g (virtualAction M sel γ H j) (H j) i - γ j i else 0) =
        (∑ j : Fin T, (if (j : ℕ) < s then M.g (virtualAction M sel γ H j) (H j) i - γ j i else 0)) +
          (M.g (virtualAction M sel γ H ⟨s, hs_lt⟩) (H ⟨s, hs_lt⟩) i - γ ⟨s, hs_lt⟩ i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨s, hs_lt⟩ : Fin T)),
          ← Finset.add_sum_erase Finset.univ
            (fun j : Fin T => if (j : ℕ) < s then M.g (virtualAction M sel γ H j) (H j) i - γ j i else 0)
            (Finset.mem_univ (⟨s, hs_lt⟩ : Fin T))]
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : (j : ℕ) ≠ s := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hiff : (j : ℕ) < s + 1 ↔ (j : ℕ) < s := by omega
      simp [hiff]
    rw [hsplit, mul_add]
    have hstep : price M sel γ H s i +
        1 / √(T : ℝ) * (M.g (virtualAction M sel γ H ⟨s, hs_lt⟩) (H ⟨s, hs_lt⟩) i - γ ⟨s, hs_lt⟩ i) ≤
        price M sel γ H (s + 1) i := by
      simp only [price, hs_lt, ↓reduceDIte, virtualAction]
      exact le_max_left _ _
    linarith

private lemma price_nonneg {k m T : ℕ} {Θ : Type*} (M : Model k m Θ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    (H : Fin T → Θ) (t : ℕ) : 0 ≤ price M sel γ H t := by
  induction t with
  | zero => simp [price]
  | succ t ih =>
    intro i; simp only [price]; split_ifs
    · exact le_max_right _ _
    · exact ih i

end OnlineWassPortDisp33

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hρ : DistEqRho M)
    (hf0 : ∀ θ, 0 ≤ M.f 0 θ) (hT : 0 < T) (c : Fin m → ℝ) (hc : 0 ≤ c)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
    (phat : Fin m → ℝ) (xhat : Θ → Fin k → ℝ) (hplan : IsFluidPlan M c Phat phat xhat)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    q * ∫ H, overshoot M sel (gammaHat M Phat xhat) c H ∂Measure.pi P ≤
      (m : ℝ) * q * (q + 1) * √(T : ℝ) + q * (m : ℝ) := by
  have hγ_nn : ∀ t i, 0 ≤ gammaHat M Phat xhat t i := fun t i => by
    unfold gammaHat
    exact integral_nonneg fun θ => hA.g_nonneg _ (hplan.xhat_mem θ) θ i
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hpt : ∀ H : Fin T → Θ,
      overshoot M sel (gammaHat M Phat xhat) c H ≤ (m : ℝ) * ((q + 1) * √(T : ℝ) + 1) := by
    intro H
    unfold overshoot
    have hcoord : ∀ i : Fin m,
        max (∑ t : Fin T, M.g (virtualAction M sel (gammaHat M Phat xhat) H t) (H t) i - (c i - 1)) 0 ≤
          (q + 1) * √(T : ℝ) + 1 := by
      intro i
      refine max_le ?_ (by positivity [hA.q_pos])
      have htel := OnlineWassPortDisp33.price_add_step_ge M sel (gammaHat M Phat xhat) H T le_rfl i
      have hif_all : ∑ j : Fin T,
          (if (j : ℕ) < T then M.g (virtualAction M sel (gammaHat M Phat xhat) H j) (H j) i -
            gammaHat M Phat xhat j i else 0) =
          (∑ j : Fin T, M.g (virtualAction M sel (gammaHat M Phat xhat) H j) (H j) i) -
            ∑ j : Fin T, gammaHat M Phat xhat j i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => if_pos j.2
      rw [hif_all] at htel
      have hpT : price M sel (gammaHat M Phat xhat) H T i ≤ q + 1 := by
        have hnorm := lemma_4 M q hA hf0 hT (gammaHat M Phat xhat) hγ_nn sel hsel H T le_rfl
        have hle := (norm_le_pi_norm (price M sel (gammaHat M Phat xhat) H T) i).trans hnorm
        rwa [Real.norm_eq_abs, abs_of_nonneg (OnlineWassPortDisp33.price_nonneg M sel _ H T i)] at hle
      have hmul := mul_le_mul_of_nonneg_left (htel.trans hpT) hsqrt_pos.le
      rw [← mul_assoc, mul_one_div_cancel hsqrt_pos.ne', one_mul] at hmul
      have hbud : ∑ j : Fin T, gammaHat M Phat xhat j i ≤ c i := hplan.budget_le i
      linarith
    calc ∑ i : Fin m, max (∑ t, M.g (virtualAction M sel (gammaHat M Phat xhat) H t) (H t) i - (c i - 1)) 0
        ≤ ∑ _i : Fin m, ((q + 1) * √(T : ℝ) + 1) := Finset.sum_le_sum fun i _ => hcoord i
      _ = (m : ℝ) * ((q + 1) * √(T : ℝ) + 1) := by simp; ring
  have hint := (regret_wellDefined M hA.toAssumption1ab hρ hT c hc (gammaHat M Phat xhat) sel hsel P).2.2.2
  have hint_le : ∫ H, overshoot M sel (gammaHat M Phat xhat) c H ∂Measure.pi P ≤
      (m : ℝ) * ((q + 1) * √(T : ℝ) + 1) := by
    have h1 := integral_mono hint (integrable_const _) hpt
    simpa [integral_const] using h1
  have hmul := mul_le_mul_of_nonneg_left hint_le hA.q_pos.le
  linarith
