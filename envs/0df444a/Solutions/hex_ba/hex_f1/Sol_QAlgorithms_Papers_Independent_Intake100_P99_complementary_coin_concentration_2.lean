-- Prove2me | solution 2 for QAlgorithms.Papers.Independent.Intake100.P99.complementary_coin_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:42:07.173825+00:00
-- url     : https://prove2.me/submissions/e85b4f74-9144-4e1c-90c1-15b02c9858b1

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_44.hex_48.Thm_HammingCount_card_weight_le_le_exp
import Theorems.hex_d9.hex_e1.Thm_HammingCount_card_weight_ge_eq_card_weight_le
import Theorems.hex_1f.hex_1b.Thm_QKD_GLLP_coinZFailure_le_sqrt_bound
import Theorems.hex_e6.hex_a1.Thm_QKD_GLLP_entropyGap_add_lt_one
import Theorems.hex_70.hex_ab.Thm_QKD_GLLP_entropyGap_spec

open QAlgorithms Finset
open QAlgorithms.Papers.Independent.Intake100.P99
open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section



/-- The bad set for the Z window is contained in the two Hamming tails. -/
theorem card_B_le (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (m : ℕ) (hm : m = ⌊(n : ℝ) * (1 / 2 - u)⌋₊) (hu2 : 0 ≤ 1 / 2 - u) :
    (((Finset.univ : Finset (Qubits n)).filter fun z : Qubits n =>
        (n : ℝ) * u ≤ |(n : ℝ) / 2 - (hammingWeight z : ℝ)|).card : ℝ)
      ≤ 2 * (((Finset.univ : Finset (Qubits n)).filter
          fun x : Qubits n => hammingWeight x ≤ m).card : ℝ) := by
  classical
  have hmn : m ≤ n := by
    rw [hm]
    have h1 : (n : ℝ) * (1 / 2 - u) ≤ (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact Nat.floor_le_of_le h1 |>.trans (by simp)
  have hsub : ((Finset.univ : Finset (Qubits n)).filter fun z : Qubits n =>
      (n : ℝ) * u ≤ |(n : ℝ) / 2 - (hammingWeight z : ℝ)|)
      ⊆ ((Finset.univ : Finset (Qubits n)).filter fun x : Qubits n => hammingWeight x ≤ m)
        ∪ ((Finset.univ : Finset (Qubits n)).filter fun x : Qubits n => n - m ≤ hammingWeight x) := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have hwn' : hammingWeight z ≤ n := by
      simpa [hammingWeight, Finset.card_univ] using
        Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => z i = true)
    have hwn : (hammingWeight z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn'
    by_cases hle : (hammingWeight z : ℝ) ≤ (n : ℝ) / 2
    · -- lower tail
      have hval : (n : ℝ) / 2 - (hammingWeight z : ℝ) = |(n : ℝ) / 2 - (hammingWeight z : ℝ)| :=
        (abs_of_nonneg (by linarith)).symm
      have hlow : (hammingWeight z : ℝ) ≤ (n : ℝ) * (1 / 2 - u) := by
        have := hz'
        rw [← hval] at this
        nlinarith
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [hm]
      exact Nat.le_floor (by exact_mod_cast hlow)
    · -- upper tail
      have hgt : (n : ℝ) / 2 < (hammingWeight z : ℝ) := not_le.mp hle
      have hval : (hammingWeight z : ℝ) - (n : ℝ) / 2 = |(n : ℝ) / 2 - (hammingWeight z : ℝ)| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have hhigh : (n : ℝ) - (n : ℝ) * (1 / 2 - u) ≤ (hammingWeight z : ℝ) := by
        have := hz'
        rw [← hval] at this
        nlinarith
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hkle : ((n - hammingWeight z : ℕ) : ℝ) ≤ (n : ℝ) * (1 / 2 - u) := by
        rw [Nat.cast_sub hwn']
        linarith
      have hk : n - hammingWeight z ≤ m := by
        rw [hm]
        exact Nat.le_floor hkle
      omega
  calc (((Finset.univ : Finset (Qubits n)).filter fun z : Qubits n =>
        (n : ℝ) * u ≤ |(n : ℝ) / 2 - (hammingWeight z : ℝ)|).card : ℝ)
      ≤ ((((Finset.univ : Finset (Qubits n)).filter fun x : Qubits n => hammingWeight x ≤ m)
          ∪ ((Finset.univ : Finset (Qubits n)).filter
            fun x : Qubits n => n - m ≤ hammingWeight x)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((((Finset.univ : Finset (Qubits n)).filter fun x : Qubits n => hammingWeight x ≤ m).card
          + ((Finset.univ : Finset (Qubits n)).filter
            fun x : Qubits n => n - m ≤ hammingWeight x).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ = 2 * (((Finset.univ : Finset (Qubits n)).filter
          fun x : Qubits n => hammingWeight x ≤ m).card : ℝ) := by
        rw [HammingCount.card_weight_ge_eq_card_weight_le n m hmn]
        push_cast
        ring

/-- A Hamming ball whose radius is the floor of `n x` is bounded by the entropy of `x`. -/
theorem count_le_exp (n r : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hr : r = ⌊(n : ℝ) * x⌋₊) :
    (((Finset.univ : Finset (Qubits n)).filter fun y : Qubits n => hammingWeight y ≤ r).card : ℝ)
      ≤ Real.exp ((n : ℝ) * Real.binEntropy x) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrx : (r : ℝ) ≤ (n : ℝ) * x := by
    rw [hr]; exact Nat.floor_le (by positivity)
  have h2r : 2 * r ≤ n := by
    have : (2 * r : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hratio0 : 0 ≤ (r : ℝ) / (n : ℝ) := by positivity
  have hratio : (r : ℝ) / (n : ℝ) ≤ x := by
    rw [div_le_iff₀ hn0]; linarith
  have hratio2 : (r : ℝ) / (n : ℝ) ≤ 2⁻¹ := by linarith
  have hmono : Real.binEntropy ((r : ℝ) / (n : ℝ)) ≤ Real.binEntropy x :=
    Real.binEntropy_strictMonoOn.monotoneOn
      (Set.mem_Icc.mpr ⟨hratio0, hratio2⟩) (Set.mem_Icc.mpr ⟨hx0, by linarith⟩) hratio
  calc (((Finset.univ : Finset (Qubits n)).filter fun y : Qubits n => hammingWeight y ≤ r).card : ℝ)
      ≤ Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ))) := HammingCount.card_weight_le_le_exp n r h2r
    _ ≤ Real.exp ((n : ℝ) * Real.binEntropy x) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hmono (le_of_lt hn0)

theorem card_S_le (n : ℕ) (hn : 1 ≤ n) (delta : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1 / 2) :
    (((Finset.univ : Finset (Qubits n)).filter fun x : Qubits n =>
        ¬ ((n : ℝ) * delta ≤ (hammingWeight x : ℝ))).card : ℝ)
      ≤ Real.exp ((n : ℝ) * Real.binEntropy delta) := by
  classical
  have hsub : ((Finset.univ : Finset (Qubits n)).filter fun x : Qubits n =>
      ¬ ((n : ℝ) * delta ≤ (hammingWeight x : ℝ)))
      ⊆ ((Finset.univ : Finset (Qubits n)).filter
          fun y : Qubits n => hammingWeight y ≤ ⌊(n : ℝ) * delta⌋₊) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    push_neg at hx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor hx'.le⟩
  calc (((Finset.univ : Finset (Qubits n)).filter fun x : Qubits n =>
        ¬ ((n : ℝ) * delta ≤ (hammingWeight x : ℝ))).card : ℝ)
      ≤ (((Finset.univ : Finset (Qubits n)).filter
          fun y : Qubits n => hammingWeight y ≤ ⌊(n : ℝ) * delta⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ Real.exp ((n : ℝ) * Real.binEntropy delta) :=
        count_le_exp n _ hn delta hd0 hd rfl

theorem sqrt_add_sq_le (T eta A : ℝ) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hTA : T ≤ A) :
    (Real.sqrt T + Real.sqrt eta) ^ 2 ≤ 2 * A + 2 * eta := by
  have h1 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
  have h2 : Real.sqrt eta ^ 2 = eta := Real.sq_sqrt heta
  nlinarith [sq_nonneg (Real.sqrt T - Real.sqrt eta), Real.sqrt_nonneg T, Real.sqrt_nonneg eta]

/-- The per-`n` quantitative bound in the main case. -/
theorem perN (delta epsilon : ℝ) (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1 / 2) (heps : 0 < epsilon)
    (hu0 : 0 ≤ entropyGap delta + epsilon) (hule : entropyGap delta + epsilon ≤ 1 / 2)
    (rho : (n : ℕ) → Matrix (Qubits n) (Qubits n) ℂ) (hstate : ∀ n, IsDensityMatrix (rho n))
    (gamma : ℝ)
    (hgam : gamma = Real.log 2 - Real.binEntropy delta
      - Real.binEntropy (1 / 2 - (entropyGap delta + epsilon)))
    (n : ℕ) (hn1 : 1 ≤ n) :
    coinZFailure (rho n) delta epsilon
      ≤ 2 * (2 * Real.exp (-gamma * (n : ℝ))) + 2 * coinXFailure (rho n) delta := by
  classical
  set u : ℝ := entropyGap delta + epsilon with hu
  set m : ℕ := ⌊(n : ℝ) * (1 / 2 - u)⌋₊ with hm
  have hn0R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hu2 : 0 ≤ 1 / 2 - u := by linarith
  -- the two counts
  have hBcount := card_B_le n hn1 u hu0 hule m hm hu2
  have hBexp : (((Finset.univ : Finset (Qubits n)).filter fun z : Qubits n =>
      (n : ℝ) * u ≤ |(n : ℝ) / 2 - (hammingWeight z : ℝ)|).card : ℝ)
      ≤ 2 * Real.exp ((n : ℝ) * Real.binEntropy (1 / 2 - u)) := by
    refine hBcount.trans ?_
    have := count_le_exp n m hn1 (1 / 2 - u) hu2 (by linarith) hm
    linarith
  have hSexp := card_S_le n hn1 delta hd0 hd1
  -- the product bound
  have hpow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have hT : (((Finset.univ : Finset (Qubits n)).filter fun z : Qubits n =>
        (n : ℝ) * u ≤ |(n : ℝ) / 2 - (hammingWeight z : ℝ)|).card : ℝ)
      * ((((Finset.univ : Finset (Qubits n)).filter fun x : Qubits n =>
            ¬ ((n : ℝ) * delta ≤ (hammingWeight x : ℝ))).card : ℝ) / 2 ^ n)
      ≤ 2 * Real.exp (-gamma * (n : ℝ)) := by
    have hS0 : (0 : ℝ) ≤ (((Finset.univ : Finset (Qubits n)).filter fun x : Qubits n =>
        ¬ ((n : ℝ) * delta ≤ (hammingWeight x : ℝ))).card : ℝ) := by positivity
    have hpow0 : (0 : ℝ) < 2 ^ n := by positivity
    calc _ ≤ (2 * Real.exp ((n : ℝ) * Real.binEntropy (1 / 2 - u)))
            * (Real.exp ((n : ℝ) * Real.binEntropy delta) / 2 ^ n) := by
          refine mul_le_mul hBexp (by exact div_le_div_of_nonneg_right hSexp hpow0.le) ?_ ?_
          · positivity
          · positivity
      _ = 2 * Real.exp (-gamma * (n : ℝ)) := by
          rw [hpow, hgam,
            show -(Real.log 2 - Real.binEntropy delta - Real.binEntropy (1 / 2 - u)) * (n : ℝ)
              = (n : ℝ) * Real.binEntropy (1 / 2 - u) + (n : ℝ) * Real.binEntropy delta
                - (n : ℝ) * Real.log 2 from by ring, Real.exp_sub, Real.exp_add]
          field_simp
  -- the leakage inequality
  have hbr := QKD.GLLP.coinZFailure_le_sqrt_bound n (rho n) (hstate n) delta epsilon
  have heta0 : 0 ≤ coinXFailure (rho n) delta := by
    rw [coinXFailure, densityEvent]
    refine Finset.sum_nonneg fun x _ => ?_
    by_cases hx : (n : ℝ) * delta ≤ (hammingWeight x : ℝ)
    · rw [if_pos hx]
      exact (Complex.le_def.mp
        (((hstate n).1.mul_mul_conjTranspose_same (hadamardN n)).diag_nonneg (i := x))).1
    · rw [if_neg hx]
  refine le_trans hbr ?_
  refine sqrt_add_sq_le _ _ _ (by positivity) heta0 hT

theorem main (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2)
    (rho : (n : ℕ) → Matrix (Qubits n) (Qubits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hX : ExponentiallySmall (fun n => coinXFailure (rho n) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => coinZFailure (rho n) delta epsilon) := by
  classical
  intro epsilon heps
  obtain ⟨hd0, hd1⟩ := hdelta
  obtain ⟨C, hC, n0, hb⟩ := hX
  obtain ⟨hf0, hf1, -⟩ := (QKD.GLLP.entropyGap_spec delta hd0 hd1 (entropyGap delta)).mpr rfl
  have hu0 : 0 ≤ entropyGap delta + epsilon := by linarith
  by_cases hule : entropyGap delta + epsilon ≤ 1 / 2
  · -- the substantive case
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum := QKD.GLLP.entropyGap_add_lt_one delta epsilon hd0 hd1 heps hule
    have hgam : Real.binEntropy delta
        + Real.binEntropy (1 / 2 - (entropyGap delta + epsilon)) < Real.log 2 := by
      rw [binEntropy2, binEntropy2, ← add_div, div_lt_one hlog2] at hsum
      exact hsum
    set gamma : ℝ := Real.log 2 - Real.binEntropy delta
      - Real.binEntropy (1 / 2 - (entropyGap delta + epsilon)) with hgdef
    have hgamma0 : 0 < gamma := by rw [hgdef]; linarith
    set c : ℝ := min gamma C / 2 with hc
    have hmin0 : 0 < min gamma C := lt_min hgamma0 hC
    have hc0 : 0 < c := by rw [hc]; linarith
    have hsix : ∀ n : ℕ, ⌈Real.log 6 / c⌉₊ ≤ n → (6 : ℝ) ≤ Real.exp (c * (n : ℝ)) := by
      intro n hn
      have h1 : Real.log 6 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rw [div_le_iff₀ hc0] at h1
      calc (6 : ℝ) = Real.exp (Real.log 6) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (c * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    refine ⟨c, hc0, max (max n0 1) ⌈Real.log 6 / c⌉₊, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right n0 1) (le_max_left _ _)) hn
    have hnn0 : n0 ≤ n := le_trans (le_trans (le_max_left n0 1) (le_max_left _ _)) hn
    have hn6 : ⌈Real.log 6 / c⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hstep := perN delta epsilon hd0 hd1 heps hu0 hule rho hstate gamma hgdef n hn1
    have hXn := hb n hnn0
    have h2c : 2 * c ≤ gamma := by rw [hc]; linarith [min_le_left gamma C]
    have h2c' : 2 * c ≤ C := by rw [hc]; linarith [min_le_right gamma C]
    have e1 : Real.exp (-gamma * (n : ℝ)) ≤ Real.exp (-(2 * c) * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have e2 : Real.exp (-C * (n : ℝ)) ≤ Real.exp (-(2 * c) * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hfinal : 6 * Real.exp (-(2 * c) * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) := by
      have hsplit : Real.exp (-c * (n : ℝ))
          = Real.exp (-(2 * c) * (n : ℝ)) * Real.exp (c * (n : ℝ)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hsplit]
      have hpos : (0 : ℝ) < Real.exp (-(2 * c) * (n : ℝ)) := Real.exp_pos _
      nlinarith [hsix n hn6, hpos]
    calc coinZFailure (rho n) delta epsilon
        ≤ 2 * (2 * Real.exp (-gamma * (n : ℝ))) + 2 * coinXFailure (rho n) delta := hstep
      _ ≤ 4 * Real.exp (-(2 * c) * (n : ℝ)) + 2 * Real.exp (-(2 * c) * (n : ℝ)) := by
          nlinarith [e1, e2, hXn]
      _ = 6 * Real.exp (-(2 * c) * (n : ℝ)) := by ring
      _ ≤ Real.exp (-c * (n : ℝ)) := hfinal
  · -- the window is wider than the range of the weight: the bad event is empty
    refine ⟨C, hC, max n0 1, fun n hn => ?_⟩
    show coinZFailure (rho n) delta epsilon ≤ Real.exp (-C * (n : ℝ))
    have hn1 : 1 ≤ n := le_trans (le_max_right n0 1) hn
    have hn0R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hz : coinZFailure (rho n) delta epsilon = 0 := by
      rw [coinZFailure, densityEvent]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hwn : hammingWeight z ≤ n := by
        simpa [hammingWeight, Finset.card_univ] using
          Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => z i = true)
      have hwnR : (hammingWeight z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
      have hw0 : (0 : ℝ) ≤ (hammingWeight z : ℝ) := Nat.cast_nonneg _
      have habs : |(n : ℝ) / 2 - (hammingWeight z : ℝ)| ≤ (n : ℝ) / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have hngt : (n : ℝ) / 2 < (n : ℝ) * (entropyGap delta + epsilon) := by
        have := not_le.mp hule
        nlinarith
      rw [if_neg (not_le.mpr (lt_of_le_of_lt habs hngt))]
    rw [hz]
    positivity

theorem solution
    (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2)
    (rho : (n : ℕ) → Matrix (Qubits n) (Qubits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hX : ExponentiallySmall (fun n => coinXFailure (rho n) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => coinZFailure (rho n) delta epsilon) :=
  main delta hdelta rho hstate hX

end
