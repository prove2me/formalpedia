-- Prove2me | solution 1 for ApproachRegret.Calibration.algorithm3_oracle
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-18T08:51:34.550458+00:00
-- url     : https://prove2.me/submissions/999247ce-41d1-43bc-af18-fc9791ab825b

import Mathlib
import Definitions.hex_9c.hex_b6.Def_ApproachRegret_Calibration_Game
import Definitions.hex_12.hex_34.Def_ApproachRegret_Calibration_Algorithms

open ApproachRegret ApproachRegret.Calibration
open ApproachRegret.ToOLO

/-! The mixed two-point forecast of Algorithm 3 (p. 43), case 3: for `i : Fin m` with
`0 < θ i`, `θ (i+1) < 0`, the weights are `θ(i)⁻¹` on `δ_i` and `-θ(i+1)⁻¹` on `δ_{i+1}`,
renormalized by `θ(i)⁻¹ - θ(i+1)⁻¹`. This is exactly the term in `IsAlg3Output`. -/
noncomputable def mixedW {m : ℕ} (θ : ApproachRegret.ToOLO.E (m + 1)) (i : Fin m) : (Fin (m + 1) → ℝ) :=
  fun j => ((θ i.castSucc)⁻¹ * (Pi.single i.castSucc (1 : ℝ) : Fin (m + 1) → ℝ) j
      - (θ i.succ)⁻¹ * (Pi.single i.succ (1 : ℝ) : Fin (m + 1) → ℝ) j)
    / ((θ i.castSucc)⁻¹ - (θ i.succ)⁻¹)

namespace P2MHole01_7c047430
theorem solution {m : ℕ} (j : Fin (m + (1 : ℕ))) :
  Pi.single j (1 : ℝ) ∈ stdSimplex ℝ (Fin (m + (1 : ℕ))) := by
  grind only [single_mem_stdSimplex]
end P2MHole01_7c047430

/-- Step 1: a point mass `δ_j = Pi.single j 1` is a probability vector. -/
lemma delta_simplex {m : ℕ} (j : Fin (m + 1)) :
    Pi.single j (1 : ℝ) ∈ stdSimplex ℝ (Fin (m + 1)) := by (first | exact P2MHole01_7c047430.solution j | (apply P2MHole01_7c047430.solution <;> assumption))

namespace P2MHole02_44d9ae8c
theorem solution {m : ℕ} (θ : E (m + (1 : ℕ))) (i : Fin m)
  (hi0 : (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) i.castSucc) < θ.ofLp i.castSucc)
  (hi1 : θ.ofLp i.succ < (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) i.succ)) :
  mixedW θ i ∈ stdSimplex ℝ (Fin (m + (1 : ℕ))) := by
  -- the hypotheses are about the coordinates of θ
  have ha : 0 < (θ i.castSucc)⁻¹ := by
    simpa using hi0
  have hb : (θ i.succ)⁻¹ < 0 := by
    simpa using hi1
  -- the renormalizing factor a - b is strictly positive
  have hd : 0 < (θ i.castSucc)⁻¹ - (θ i.succ)⁻¹ := by
    nlinarith
  set a := (θ i.castSucc)⁻¹ with ha_def
  set b := (θ i.succ)⁻¹ with hb_def
  set d := a - b with hd_def
  have hd0 : d ≠ 0 := by
    nlinarith
  -- every coordinate is nonnegative
  have hpos : ∀ j : Fin (m + 1), 0 ≤ mixedW θ i j := by
    intro j
    set δ1 := (Pi.single i.castSucc (1 : ℝ) : Fin (m + 1) → ℝ) with δ1_def
    set δ2 := (Pi.single i.succ (1 : ℝ) : Fin (m + 1) → ℝ) with δ2_def
    have hδ1 : 0 ≤ δ1 j := by
      rw [δ1_def, Pi.single_apply]
      split_ifs <;> norm_num
    have hδ2 : 0 ≤ δ2 j := by
      rw [δ2_def, Pi.single_apply]
      split_ifs <;> norm_num
    have h1 : 0 ≤ a * δ1 j := by
      nlinarith
    have h2 : 0 ≤ -b * δ2 j := by
      have hneg : -b > 0 := by linarith [hb]
      nlinarith
    have hnum : 0 ≤ a * δ1 j - b * δ2 j := by
      calc
        _ = a * δ1 j + (-b * δ2 j) := by ring
        _ ≥ 0 := add_nonneg h1 h2
    simpa [mixedW] using div_nonneg hnum hd.le
  -- the coordinates add up to 1
  have hsum : ∑ j : Fin (m + 1), mixedW θ i j = 1 := by
    set δ1 := (Pi.single i.castSucc (1 : ℝ) : Fin (m + 1) → ℝ) with δ1_def
    set δ2 := (Pi.single i.succ (1 : ℝ) : Fin (m + 1) → ℝ) with δ2_def
    have h1 : ∑ j, δ1 j = 1 := by
      rw [δ1_def]
      simp
    have h2 : ∑ j, δ2 j = 1 := by
      rw [δ2_def]
      simp
    have hsummand : ∀ j, mixedW θ i j = (a / d) * δ1 j - (b / d) * δ2 j := by
      intro j
      simp [mixedW]
      ring
    calc
      _ = ∑ j, ((a / d) * δ1 j - (b / d) * δ2 j) := by
        rw [Finset.sum_congr rfl (fun j _ => hsummand j)]
      _ = ∑ j, (a / d) * δ1 j - ∑ j, (b / d) * δ2 j := Finset.sum_sub_distrib _ _
      _ = (a / d) * ∑ j, δ1 j - (b / d) * ∑ j, δ2 j := by
        rw [Finset.mul_sum, Finset.mul_sum]
      _ = 1 := by
        rw [h1, h2]
        field_simp [hd0]
        exact hd_def.symm
  simp [stdSimplex, hpos, hsum]
end P2MHole02_44d9ae8c

/-- Step 2: the mixed two-point forecast of Step 3 of Algorithm 3 is a probability vector. -/
lemma mixed_simplex {m : ℕ} (θ : ApproachRegret.ToOLO.E (m + 1)) (i : Fin m)
    (hi0 : 0 < θ i.castSucc) (hi1 : θ i.succ < 0) :
    mixedW θ i ∈ stdSimplex ℝ (Fin (m + 1)) := by (first | exact P2MHole02_44d9ae8c.solution θ i hi0 hi1 | (apply P2MHole02_44d9ae8c.solution <;> assumption))

namespace P2MHole03_56ab0769
theorem solution {m : ℕ} (hm : (1 : ℕ) ≤ m) (θ : E (m + (1 : ℕ)))
  (h0 : θ.ofLp (0 : Fin (m + (1 : ℕ))) ≤ (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) (0 : Fin (m + (1 : ℕ))))) (y : ℝ)
  (hy : y ∈ Set.Icc (0 : ℝ) (1 : ℝ)) :
  inner ℝ (payoff m (Pi.single (0 : Fin (m + (1 : ℕ))) (1 : ℝ)) y) θ ≤ eps m / (2 : ℝ) := by
  have hy0 : 0 ≤ y := hy.1
  have hθ0 : θ 0 ≤ 0 := by simpa using h0
  have hsum : (∑ i : Fin (m + (1 : ℕ)),
          ((Pi.single (0 : Fin (m + (1 : ℕ))) (1 : ℝ)) : Fin (m + (1 : ℕ)) → ℝ) i *
            (y - ((i : ℕ) : ℝ) / (m : ℝ)) * θ i) =
      y * θ 0 := by
    rw [Fintype.sum_eq_single (0 : Fin (m + (1 : ℕ))) (fun i hne => by simp [hne])]
    simp
  calc
    inner ℝ (payoff m (Pi.single (0 : Fin (m + (1 : ℕ))) (1 : ℝ)) y) θ
        = ∑ i : Fin (m + (1 : ℕ)),
            ((Pi.single (0 : Fin (m + (1 : ℕ))) (1 : ℝ)) : Fin (m + (1 : ℕ)) → ℝ) i *
              (y - ((i : ℕ) : ℝ) / (m : ℝ)) * θ i := by
      simp [payoff, PiLp.inner_apply, mul_comm]
    _ = y * θ 0 := hsum
    _ ≤ 0 := by
      nlinarith
    _ ≤ eps m / (2 : ℝ) := by
      have hpos : 0 < eps m := by
        have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
        simp [eps]
        positivity
      exact div_nonneg (le_of_lt hpos) (by norm_num)
end P2MHole03_56ab0769

/-- Step 3: with `w = δ₀` and `θ 0 ≤ 0`, `⟨u(w, y), θ⟩ = θ 0 · y ≤ 0 ≤ ε/2`. -/
lemma inner_delta0 {m : ℕ} (hm : 1 ≤ m) (θ : ApproachRegret.ToOLO.E (m + 1)) (h0 : θ 0 ≤ 0)
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    inner ℝ (payoff m (Pi.single 0 (1 : ℝ)) y) θ ≤ eps m / 2 := by (first | exact P2MHole03_56ab0769.solution hm θ h0 y hy | (apply P2MHole03_56ab0769.solution <;> assumption))

namespace P2MHole04_18955a53
theorem solution {m : ℕ} (hm : (1 : ℕ) ≤ m) (θ : E (m + (1 : ℕ)))
  (hml : (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) (Fin.last m)) ≤ θ.ofLp (Fin.last m)) (y : ℝ)
  (hy : y ∈ Set.Icc (0 : ℝ) (1 : ℝ)) :
  inner ℝ (payoff m (Pi.single (Fin.last m) (1 : ℝ)) y) θ ≤ eps m / (2 : ℝ) := by
  set p : E (m + 1) := payoff m (Pi.single (Fin.last m) (1 : ℝ)) y with hp
  have hinner : inner ℝ p θ = ∑ i : Fin (m + 1), p i * θ i := by
    simp [PiLp.inner_apply, mul_comm]
  have hpay : ∀ i : Fin (m + 1),
      p i = ((Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ) i) *
        (y - ((i : ℕ) : ℝ) / (m : ℝ)) := by
    intro i
    simp [p, payoff, PiLp.toLp_apply]
  have hterm : ∀ i : Fin (m + 1), p i * θ i ≤ 0 := by
    intro i
    by_cases h : i = Fin.last m
    · subst h
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hdiv : ((m : ℕ) : ℝ) / (m : ℝ) = 1 := by
        field_simp [hmpos.ne']
      have hpy' : p (Fin.last m) = 1 * (y - 1) := by
        rw [hpay (Fin.last m)]
        simp [hdiv]
      rw [hpy']
      have h1 : 0 ≤ θ (Fin.last m) := by simpa using hml
      have h2 : y - 1 ≤ 0 := by linarith [hy.2]
      simp
      rw [mul_comm]
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    · have h0 : ((Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ) i) = 0 := by
        simp [h]
      have hpy' : p i = 0 := by
        rw [hpay i, h0]
        ring
      simpa [hpy']
  calc
    inner ℝ p θ
        = ∑ i : Fin (m + 1), p i * θ i := hinner
    _ ≤ ∑ i : Fin (m + 1), (0 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact hterm i
    _ = 0 := by simp
    _ ≤ eps m / 2 := by
      have hpos : (0 : ℝ) < m := by exact_mod_cast hm
      apply div_nonneg
      · exact div_nonneg zero_le_one hpos.le
      · norm_num
end P2MHole04_18955a53

/-- Step 4: with `w = δ_m` and `θ m ≥ 0`, `⟨u(w, y), θ⟩ = θ m · (y − 1) ≤ 0 ≤ ε/2`. -/
lemma inner_delta_last {m : ℕ} (hm : 1 ≤ m) (θ : ApproachRegret.ToOLO.E (m + 1))
    (hml : 0 ≤ θ (Fin.last m)) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    inner ℝ (payoff m (Pi.single (Fin.last m) (1 : ℝ)) y) θ ≤ eps m / 2 := by (first | exact P2MHole04_18955a53.solution hm θ hml y hy | (apply P2MHole04_18955a53.solution <;> assumption))

namespace P2MHole05_8426f39f
theorem solution {m : ℕ} (hm : (1 : ℕ) ≤ m) (θ : E (m + (1 : ℕ))) (i : Fin m)
  (hi1 : θ.ofLp i.succ = (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) i.succ)) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 : ℝ)) :
  inner ℝ (payoff m (Pi.single i.succ (1 : ℝ)) y) θ ≤ eps m / (2 : ℝ) := by
  have hθ0 : θ i.succ = 0 := by
    dsimp [PiLp]
    exact hi1
  have hinner : inner ℝ (payoff m (Pi.single i.succ (1 : ℝ)) y) θ =
      ∑ j : Fin (m + 1), (payoff m (Pi.single i.succ (1 : ℝ)) y).ofLp j * (θ.ofLp j) := by
    simp [PiLp.inner_apply, mul_comm]
  have hterm (j : Fin (m + 1)) : (payoff m (Pi.single i.succ (1 : ℝ)) y).ofLp j * (θ.ofLp j) = 0 := by
    by_cases hj : j = i.succ
    · subst hj
      simp [payoff, Pi.single_apply, hθ0]
    · simp [payoff, Pi.single_apply, if_neg hj]
  have hsum : (∑ j : Fin (m + 1), (payoff m (Pi.single i.succ (1 : ℝ)) y).ofLp j * (θ.ofLp j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact hterm j
  rw [hinner, hsum]
  rw [eps]
  exact div_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg m)) (by norm_num)
end P2MHole05_8426f39f

/-- Step 5: with `w = δ_{i+1}` and `θ(i+1) = 0`, `⟨u(w, y), θ⟩ = 0 ≤ ε/2`. -/
lemma inner_delta_succ {m : ℕ} (hm : 1 ≤ m) (θ : ApproachRegret.ToOLO.E (m + 1)) (i : Fin m)
    (hi1 : θ i.succ = 0) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    inner ℝ (payoff m (Pi.single i.succ (1 : ℝ)) y) θ ≤ eps m / 2 := by (first | exact P2MHole05_8426f39f.solution hm θ i hi1 y hy | (apply P2MHole05_8426f39f.solution <;> assumption))

namespace P2MHole06_f7d52a13
theorem solution {m : ℕ} (hm : (1 : ℕ) ≤ m) (θ : E (m + (1 : ℕ))) (hθ : θ ∈ cube (m + (1 : ℕ))) (i : Fin m)
  (hi0 : (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) i.castSucc) < θ.ofLp i.castSucc)
  (hi1 : θ.ofLp i.succ < (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) i.succ)) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 : ℝ)) :
  inner ℝ (payoff m (mixedW θ i) y) θ ≤ eps m / (2 : ℝ) := by
  set a := θ i.castSucc with ha
  set b := θ i.succ with hb
  set c := -b with hc
  set d := a⁻¹ - b⁻¹ with hd
  have hac : 0 < a := by simpa [ha] using hi0
  have hbc : 0 < c := by rw [hc]; linarith
  have h1a : a ≤ 1 := by
    rw [← abs_of_nonneg (le_of_lt hac)]
    exact hθ i.castSucc
  have h1c : c ≤ 1 := by
    rw [hc, ← abs_of_neg hi1]
    exact hθ i.succ
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have ht : (i.castSucc).1 = (i.succ).1 := congrArg (fun x : Fin (m + 1) => x.1) h
    simp at ht
  have ha1 : 1 ≤ a⁻¹ := by
    have h : a * a⁻¹ = 1 := by field_simp [ne_of_gt hac]
    have this : a * a⁻¹ ≤ 1 * a⁻¹ := mul_le_mul_of_nonneg_right h1a (le_of_lt (inv_pos.mpr hac))
    simpa [h, one_mul] using this
  have hc1 : 1 ≤ c⁻¹ := by
    have h : c * c⁻¹ = 1 := by field_simp [ne_of_gt hbc]
    have this : c * c⁻¹ ≤ 1 * c⁻¹ := mul_le_mul_of_nonneg_right h1c (le_of_lt (inv_pos.mpr hbc))
    simpa [h, one_mul] using this
  have hd2 : 2 ≤ d := by
    rw [hd, sub_eq_add_neg, show -b⁻¹ = c⁻¹ from by rw [neg_inv, ← hc]]
    linarith
  set w := mixedW θ i with hw
  have hinner : inner ℝ (payoff m w y) θ = ∑ j : Fin (m + 1), (payoff m w y) j * θ j := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner]
  have hpay : (∑ j : Fin (m + 1), (payoff m w y) j * θ j) =
      ∑ j : Fin (m + 1), w j * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j := by
    rw [payoff]
  rw [hpay, hw]
  simp only [mixedW, Pi.single_apply]
  rw [← hd]
  have hsplit :
      (∑ j : Fin (m + 1), (((a⁻¹ * (if j = i.castSucc then (1 : ℝ) else 0) -
        b⁻¹ * (if j = i.succ then (1 : ℝ) else 0)) /
        d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j)) =
        (∑ j : Fin (m + 1), ((a⁻¹ * (if j = i.castSucc then (1 : ℝ) else 0)) /
          d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j) +
        (∑ j : Fin (m + 1), ((-(b⁻¹) * (if j = i.succ then (1 : ℝ) else 0)) /
          d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => by split_ifs <;> ring)
  rw [hsplit]
  have hdpos : 0 < d := by linarith
  have hmn : (0 : ℕ) < m := by omega
  have ht1 :
      (∑ j : Fin (m + 1), ((a⁻¹ * (if j = i.castSucc then (1 : ℝ) else 0)) /
        d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j) =
        (y - ((i.castSucc : ℕ) : ℝ) / (m : ℝ)) / d := by
    have habs : (∑ j : Fin (m + 1), ((a⁻¹ * (if j = i.castSucc then (1 : ℝ) else 0)) /
        d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j) =
        (∑ j : Fin (m + 1), if j = i.castSucc then
          (a⁻¹ / d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j
        else 0) := by
      exact Finset.sum_congr rfl (fun j hj => by
        by_cases hjc : j = i.castSucc
        · simp [hjc]
        · simp [hjc])
    rw [habs]
    rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin (m + 1))) (i.castSucc)
        fun j => (a⁻¹ / d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j]
    simp [Finset.mem_univ, ha.symm]
    field_simp [show a ≠ 0 from by linarith]
  have ht2 :
      (∑ j : Fin (m + 1), ((-(b⁻¹) * (if j = i.succ then (1 : ℝ) else 0)) /
        d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j) =
        -((y - ((i.succ : ℕ) : ℝ) / (m : ℝ))) / d := by
    have habs : (∑ j : Fin (m + 1), ((-(b⁻¹) * (if j = i.succ then (1 : ℝ) else 0)) /
        d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j) =
        (∑ j : Fin (m + 1), if j = i.succ then
          (-b⁻¹ / d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j
        else 0) := by
      exact Finset.sum_congr rfl (fun j hj => by
        by_cases hjc : j = i.succ
        · simp [hjc]
        · simp [hjc])
    rw [habs]
    rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin (m + 1))) (i.succ)
        fun j => (-b⁻¹ / d) * (y - ((j : ℕ) : ℝ) / (m : ℝ)) * θ j]
    simp [Finset.mem_univ, hb.symm]
    field_simp [show b ≠ 0 from by linarith]
    ring
  rw [ht1, ht2]
  have hcomb : (y - ((i.castSucc : ℕ) : ℝ) / (m : ℝ)) / d +
      (-((y - ((i.succ : ℕ) : ℝ) / (m : ℝ)))) / d = (1 / (m : ℝ)) / d := by
    field_simp [ne_of_gt hdpos, ne_of_gt (by exact_mod_cast hmn)]
    ring_nf
    norm_num
  rw [hcomb]
  have hfinal : (1 / (m : ℝ)) / d ≤ eps m / (2 : ℝ) := by
    rw [eps]
    have h : 1 / d ≤ 1 / 2 := (one_div_le_one_div hdpos (by norm_num)).mpr hd2
    calc (1 / (m : ℝ)) / d = (1 / (m : ℝ)) * (1 / d) := by
          rw [one_div]
          ring
      _ ≤ (1 / (m : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (1 / (m : ℝ)) / 2 := by
          rw [one_div]
          ring
  exact hfinal
end P2MHole06_f7d52a13

/-- Step 6 (key estimate): for the mixed forecast, `⟨u(w, y), θ⟩ = ε / (θ(i)⁻¹ − θ(i+1)⁻¹)`
(the `y`-terms cancel), and the cube bounds give `θ(i)⁻¹ − θ(i+1)⁻¹ ≥ 2`, hence `≤ ε/2`. -/
-- riskiest
lemma inner_mixed {m : ℕ} (hm : 1 ≤ m) (θ : ApproachRegret.ToOLO.E (m + 1)) (hθ : θ ∈ cube (m + 1))
    (i : Fin m) (hi0 : 0 < θ i.castSucc) (hi1 : θ i.succ < 0) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    inner ℝ (payoff m (mixedW θ i) y) θ ≤ eps m / 2 := by (first | exact P2MHole06_f7d52a13.solution hm θ hθ i hi0 hi1 y hy | (apply P2MHole06_f7d52a13.solution <;> assumption))

namespace P2MHole07_b2e508a3
/-- The `succ` of the last index of `Fin m` (as a value) is `Fin.last m`. -/
theorem sol_last_succlast {m : ℕ} (hm : (1 : ℕ) ≤ m) :
    (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
  Fin.eq_of_val_eq (Nat.sub_add_cancel hm)

/-- If `i = 0`, then `i.castSucc` is `0`. -/
theorem sol_zero_castSucc {m : ℕ} {i : Fin m} (h : i.val = 0) :
    i.castSucc = (0 : Fin (m + 1)) :=
  Fin.eq_of_val_eq (by simp [h])

/-- `i.castSucc` is, as a value, `⟨i.val, ·⟩`. -/
theorem sol_castSucc_mk {m : ℕ} (i : Fin m) :
    i.castSucc = (⟨i.val, by omega⟩ : Fin (m + 1)) := by
  rfl

/-- If `i ≠ 0`, then the `succ` of `⟨i.val - 1, ·⟩` is `⟨i.val, ·⟩`. -/
theorem sol_succ_pred_mk {m : ℕ} {i : Fin m} (h1 : 1 ≤ i.val) :
    (⟨i.val - 1, by omega⟩ : Fin m).succ = (⟨i.val, by omega⟩ : Fin (m + 1)) :=
  Fin.eq_of_val_eq (Nat.sub_add_cancel h1)

/-- If `i ≠ 0`, then `⟨i.val - 1, ·⟩ < i`. -/
theorem sol_predlt {m : ℕ} {i : Fin m} (h : i.val ≠ 0) :
    (⟨i.val - 1, by omega⟩ : Fin m) < i :=
  Fin.mk_lt_of_lt_val (Nat.sub_lt (Nat.zero_lt_of_ne_zero h) (by omega))

theorem solution {m : ℕ} (hm : (1 : ℕ) ≤ m) (θ : E (m + (1 : ℕ)))
  (h0 : (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) (0 : Fin (m + (1 : ℕ)))) < θ.ofLp (0 : Fin (m + (1 : ℕ))))
  (hm1 : θ.ofLp (Fin.last m) < (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) (Fin.last m))) :
  ∃ (i : Fin m),
    (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) i.castSucc) < θ.ofLp i.castSucc ∧
      θ.ofLp i.succ ≤ (0 : (fun (x : Fin (m + (1 : ℕ))) => ℝ) i.succ) := by
  have hP : ∃ (i : Fin m), θ.ofLp i.succ ≤ 0 := by
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    rw [sol_last_succlast hm]
    linarith
  let i : Fin m := Fin.find (fun i => θ.ofLp i.succ ≤ 0) hP
  have hP_i : θ.ofLp i.succ ≤ 0 := by
    apply Fin.find_spec hP
  have hpos : 0 < θ.ofLp i.castSucc := by
    by_cases h : i.val = 0
    · rw [sol_zero_castSucc h]
      exact h0
    · have h1 : 1 ≤ i.val := Nat.succ_le_of_lt (Nat.zero_lt_of_ne_zero h)
      have hgt : 0 < θ.ofLp (⟨i.val - 1, by omega⟩ : Fin m).succ := by
        have hjlt : (⟨i.val - 1, by omega⟩ : Fin m) < i := sol_predlt h
        exact not_le.mp (Fin.find_min hP hjlt)
      rw [sol_castSucc_mk i, (sol_succ_pred_mk h1).symm]
      exact hgt
  refine ⟨i, ⟨hpos, hP_i⟩⟩
end P2MHole07_b2e508a3

/-- Step 7: a sequence starting positive and ending negative has a sign change between
consecutive indices. -/
lemma sign_change_exists {m : ℕ} (hm : 1 ≤ m) (θ : ApproachRegret.ToOLO.E (m + 1))
    (h0 : 0 < θ 0) (hm1 : θ (Fin.last m) < 0) :
    ∃ i : Fin m, 0 < θ i.castSucc ∧ θ i.succ ≤ 0 := by (first | exact P2MHole07_b2e508a3.solution hm θ h0 hm1 | (apply P2MHole07_b2e508a3.solution <;> assumption))

/-- Algorithm 3 and its check (p. 43): for `m ≥ 1` and every `θ ∈ B∞(1) ⊂ ℝ^{m+1}`, Algorithm 3
returns some `w`, and every output `w` is a distribution in `Δ_{m+1}` with
`⟨u(w, y), θ⟩ ≤ ε/2 = 1/(2m)` for every outcome `y ∈ [0, 1]`. -/
theorem solution (m : ℕ) (hm : 1 ≤ m) (θ : ApproachRegret.ToOLO.E (m + 1)) (hθ : θ ∈ cube (m + 1)) :
    (∃ w, IsAlg3Output m θ w) ∧
      ∀ w, IsAlg3Output m θ w →
        w ∈ stdSimplex ℝ (Fin (m + 1)) ∧
          ∀ y ∈ Set.Icc (0 : ℝ) 1, inner ℝ (payoff m w y) θ ≤ eps m / 2 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : θ 0 ≤ 0
    · exact ⟨Pi.single 0 (1 : ℝ), Or.inl ⟨h0, rfl⟩⟩
    · have h0' : 0 < θ 0 := not_le.mp h0
      by_cases hlast : 0 ≤ θ (Fin.last m)
      · exact ⟨Pi.single (Fin.last m) (1 : ℝ), Or.inr (Or.inl ⟨h0', hlast, rfl⟩)⟩
      · have hlast' : θ (Fin.last m) < 0 := not_le.mp hlast
        obtain ⟨i, hi0, hi1⟩ := sign_change_exists hm θ h0' hlast'
        by_cases hs0 : θ i.succ = 0
        · exact ⟨Pi.single i.succ (1 : ℝ),
            Or.inr (Or.inr ⟨h0', hlast', ⟨i, hi0, hi1, fun _ => rfl, fun h => absurd hs0 h⟩⟩)⟩
        · exact ⟨mixedW θ i,
            Or.inr (Or.inr ⟨h0', hlast', ⟨i, hi0, hi1, fun h => absurd h hs0, fun _ => rfl⟩⟩)⟩
  · intro w hw
    rcases hw with (⟨h0, rfl⟩ | ⟨h0, hmlast, rfl⟩ | ⟨h0, hmlast, ⟨i, hi0, hi1, h3a, h3b⟩⟩)
    · refine ⟨delta_simplex 0, fun y hy => ?_⟩
      exact inner_delta0 hm θ h0 y hy
    · refine ⟨delta_simplex (Fin.last m), fun y hy => ?_⟩
      exact inner_delta_last hm θ hmlast y hy
    · by_cases hs0 : θ i.succ = 0
      · have hw' : w = Pi.single i.succ (1 : ℝ) := h3a hs0
        rw [hw']
        refine ⟨delta_simplex i.succ, fun y hy => inner_delta_succ hm θ i hs0 y hy⟩
      · have hi1' : θ i.succ < 0 := lt_of_le_of_ne hi1 hs0
        have hw' : w = mixedW θ i := h3b hs0
        rw [hw']
        refine ⟨mixed_simplex θ i hi0 hi1', fun y hy => inner_mixed hm θ hθ i hi0 hi1' y hy⟩
