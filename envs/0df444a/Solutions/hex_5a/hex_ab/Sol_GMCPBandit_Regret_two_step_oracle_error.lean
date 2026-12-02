-- Prove2me | solution 1 for GMCPBandit.Regret.two_step_oracle_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:03:44.680167+00:00
-- url     : https://prove2.me/submissions/980c13d3-460a-4fba-8a2e-6398723bbcb9

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_46.hex_81.Thm_GMCPBandit_Regret_weighted_lasso_cone_error

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (sel : WLSelector d)
    (hsel : IsWLSelector g Rmax b sel) (n : ℕ) (hn : 1 ≤ n) (D : Fin n → (Fin d → ℝ) × ℝ)
    (hD : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax) (S : Finset (Fin d)) (βs G : Fin d → ℝ)
    (hβs : l1 βs ≤ b) (hsupp : ∀ j, j ∉ S → βs j = 0) (lam a c : ℝ) (hlam : 0 < lam)
    (hc : 0 < c) (hca : 15 ≤ c * a)
    (hgrad : ∀ j, |G j| ≤ lam / 4) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : ∀ j, |G j| ≤ γ)
    (hγlam : γ ≤ lam / 4) (hβmin : ∀ j ∈ S, 5 * lam / c + a * lam ≤ |βs j|)
    (hconv : ∀ β' ∈ feasibleBall d b,
      G ⬝ᵥ (β' - βs) ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n)
    (hcurv : ∀ β' ∈ feasibleBall d b,
      l1 (restrictTo Sᶜ (β' - βs)) ≤ 3 * l1 (restrictTo S (β' - βs)) →
      c * l1 (restrictTo S (β' - βs)) ^ 2 ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n - G ⬝ᵥ (β' - βs)) :
    l1 (twoStepEst sel lam a n D - βs) ≤ 4 * γ / c := by
  classical
  have ha : 0 < a := by
    by_contra h; push_neg at h; nlinarith
  set L : (Fin d → ℝ) → ℝ := fun β' => (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n with hL
  have hβsb : βs ∈ feasibleBall d b := hβs
  have hobj : ∀ w β', wlObjective g D w β' = L β' + ∑ j, w j * |β' j| := by
    intro w β'; rfl
  -- step 1
  set β1 := sel n D (fun _ => lam) with hβ1
  have hs1 := (hsel.1 n hn D hD (fun _ => lam) (fun _ => hlam.le))
  have hb1 : β1 ∈ feasibleBall d b := hs1.1
  have hopt1 := hs1.2 βs hβsb
  rw [hobj, hobj] at hopt1
  have e1 := weighted_lasso_cone_error S L G (fun _ => lam) βs β1 lam lam (lam / 4) c hc hsupp
    (fun _ => hlam.le) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by positivity) hlam.le
    (by linarith) (by linarith) hopt1 (hconv β1 hb1) hgrad (hcurv β1 hb1)
  have herr1 : l1 (β1 - βs) ≤ 5 * lam / c := by
    have := e1.2.2; rw [show 4 * (lam + lam / 4) / c = 5 * lam / c by ring] at this; exact this
  -- step 2 weights
  set w : Fin d → ℝ := fun j => if β1 j ≠ 0 then mcpDeriv lam a |β1 j| else lam with hw
  have hw0 : ∀ j, 0 ≤ w j := by
    intro j; simp only [hw]; split_ifs
    · exact le_max_left _ _
    · exact hlam.le
  have hwle : ∀ j, w j ≤ lam := by
    intro j; simp only [hw]; split_ifs
    · unfold mcpDeriv
      refine max_le hlam.le ?_
      have : 0 ≤ |β1 j| / a := div_nonneg (abs_nonneg _) ha.le
      linarith
    · exact le_rfl
  have hcoord : ∀ j, j ∉ S → |β1 j| ≤ 5 * lam / c := by
    intro j hj
    have : |β1 j| = |(β1 - βs) j| := by simp [hsupp j hj]
    rw [this]
    refine le_trans ?_ herr1
    unfold l1
    exact Finset.single_le_sum (f := fun i => |(β1 - βs) i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ j)
  have hwSc : ∀ j, j ∉ S → lam - 5 * lam / (c * a) ≤ w j := by
    intro j hj
    have hq : |β1 j| / a ≤ 5 * lam / (c * a) := by
      rw [show 5 * lam / (c * a) = (5 * lam / c) / a by field_simp]
      exact div_le_div_of_nonneg_right (hcoord j hj) ha.le
    have hpos : 0 ≤ 5 * lam / (c * a) := by positivity
    simp only [hw]; split_ifs
    · unfold mcpDeriv; exact le_trans (by linarith) (le_max_right _ _)
    · linarith
  have hfrac : 5 * lam / (c * a) ≤ lam / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- on the support the weights vanish
  have hwS : ∀ j ∈ S, w j ≤ 0 := by
    intro j hj
    have hdiff : |β1 j - βs j| ≤ 5 * lam / c := by
      refine le_trans ?_ herr1
      unfold l1
      exact Finset.single_le_sum (f := fun i => |(β1 - βs) i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ j)
    have hbig : a * lam ≤ |β1 j| := by
      have h1 := hβmin j hj
      have h2 : |βs j| ≤ |β1 j| + |β1 j - βs j| := by
        have := abs_sub_abs_le_abs_sub (βs j) (β1 j)
        rw [abs_sub_comm] at this; linarith
      linarith
    have hne : β1 j ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hbig
      have : 0 < a * lam := mul_pos ha hlam
      linarith
    simp only [hw, if_pos hne]
    unfold mcpDeriv
    refine max_le le_rfl ?_
    rw [sub_nonpos, le_div_iff₀ ha]
    linarith
  set β2 := sel n D w with hβ2
  have hs2 := hsel.1 n hn D hD w hw0
  have hopt2 := hs2.2 βs hβsb
  rw [hobj, hobj] at hopt2
  have e2 := weighted_lasso_cone_error S L G w βs β2 0 (lam - 5 * lam / (c * a)) γ c hc
    hsupp hw0 hwS hwSc hγ0 le_rfl (by linarith) (by linarith)
    hopt2 (hconv β2 hs2.1) hγ (hcurv β2 hs2.1)
  have : twoStepEst sel lam a n D = β2 := rfl
  rw [this]
  have := e2.2.2; rw [show 4 * (0 + γ) / c = 4 * γ / c by ring] at this; exact this

