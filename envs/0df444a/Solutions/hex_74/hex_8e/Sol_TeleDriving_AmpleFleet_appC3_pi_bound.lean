-- Prove2me | solution 1 for TeleDriving.AmpleFleet.appC3_pi_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:47:43.270928+00:00
-- url     : https://prove2.me/submissions/3f60fa36-f293-4f47-8943-eae2fd8b51c2

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AmpleFleet

theorem main (mu : ℕ → ℝ → ℝ) (s lam : ℝ) (mbar m : ℕ) (hA1 : TeleDriving.ScarceFleet.Assumption1 mu s)
    (hA2 : TeleDriving.ScarceFleet.Assumption2 mu mbar) (hsize : TeleDriving.ScarceFleet.StandingSize mu s mbar m lam)
    (hreg : TeleDriving.ScarceFleet.IsSupplyRich mu lam m) (q3 : ℝ)
    (hq3 : q3 ∈ Set.Icc (1 : ℝ) m ∧ TeleDriving.ScarceFleet.rho mu lam m q3 = 1 ∧
      ∀ q ∈ Set.Icc (1 : ℝ) m, (TeleDriving.ScarceFleet.rho mu lam m q < 1 ↔ q3 < q)) :
    ∀ n : ℕ, n ∈ Set.Icc 1 m → q3 < (n : ℝ) →
      TeleDriving.ScarceFleet.piMN mu lam m n n < 1 / ((n : ℝ) - (⌊q3⌋₊ : ℝ)) := by
  intro n hn hqn
  obtain ⟨hs, hpos, -⟩ := hA1
  obtain ⟨-, h1s, -⟩ := hsize
  have hlam : 0 < lam := lt_trans (by positivity) h1s
  have hq1 : (1:ℝ) ≤ q3 := hq3.1.1
  set j := ⌊q3⌋₊ with hj
  have hjle : (j:ℝ) ≤ q3 := Nat.floor_le (by linarith)
  have hjn : j < n := by exact_mod_cast lt_of_le_of_lt hjle hqn
  have hrpos : ∀ k : ℕ, 1 ≤ k → k ≤ m → 0 < TeleDriving.ScarceFleet.rho mu lam m (k:ℝ) := by
    intro k hk1 hkm
    unfold TeleDriving.ScarceFleet.rho
    have hk : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have := hpos m k ⟨hk, by exact_mod_cast hkm⟩
    positivity
  have hrlt : ∀ k : ℕ, j < k → k ≤ m → TeleDriving.ScarceFleet.rho mu lam m (k:ℝ) < 1 := by
    intro k hjk hkm
    have hk1 : (1:ℝ) ≤ k := by
      have : 1 ≤ k := by
        have : 1 ≤ j := Nat.le_floor (by simpa using hq1)
        omega
      exact_mod_cast this
    have hqk : q3 < (k:ℝ) := by
      have := Nat.lt_floor_add_one q3
      have : q3 < (j:ℝ) + 1 := this
      have : (j:ℝ) + 1 ≤ k := by exact_mod_cast hjk
      linarith
    exact (hq3.2.2 k ⟨hk1, by exact_mod_cast hkm⟩).2 hqk
  have hwpos : ∀ i : ℕ, i ≤ m → 0 < TeleDriving.ScarceFleet.weight mu lam m i := by
    intro i hi
    unfold TeleDriving.ScarceFleet.weight
    apply Finset.prod_pos
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hrpos k hk.1 (le_trans hk.2 hi)
  have hnm : n ≤ m := hn.2
  have hdec : ∀ d : ℕ, ∀ i, j < i → i + d ≤ n →
      TeleDriving.ScarceFleet.weight mu lam m (i + d) ≤ TeleDriving.ScarceFleet.weight mu lam m i := by
    intro d
    induction d with
    | zero => intro i _ _; simp
    | succ d ih =>
      intro i hi hid
      have h1 := ih i hi (by omega)
      have : TeleDriving.ScarceFleet.weight mu lam m (i + (d+1)) =
          TeleDriving.ScarceFleet.weight mu lam m (i + d) * TeleDriving.ScarceFleet.rho mu lam m ((i+d+1 : ℕ):ℝ) := by
        unfold TeleDriving.ScarceFleet.weight
        rw [← add_assoc, Finset.prod_Icc_succ_top (by omega)]
      rw [this]
      have hr := hrlt (i+d+1) (by omega) (by omega)
      have hw := hwpos (i+d) (by omega)
      nlinarith
  have hwn : ∀ i, j < i → i ≤ n →
      TeleDriving.ScarceFleet.weight mu lam m n ≤ TeleDriving.ScarceFleet.weight mu lam m i := by
    intro i hi hin
    have := hdec (n - i) i hi (by omega)
    rwa [show i + (n - i) = n by omega] at this
  unfold TeleDriving.ScarceFleet.piMN
  have hden : 0 < 1 + ∑ i ∈ Finset.Icc 1 n, TeleDriving.ScarceFleet.weight mu lam m i := by
    have : 0 ≤ ∑ i ∈ Finset.Icc 1 n, TeleDriving.ScarceFleet.weight mu lam m i :=
      Finset.sum_nonneg (fun i hi => (hwpos i (le_trans (Finset.mem_Icc.1 hi).2 hnm)).le)
    linarith
  have hsum : ((n - j : ℕ) : ℝ) * TeleDriving.ScarceFleet.weight mu lam m n ≤
      ∑ i ∈ Finset.Icc 1 n, TeleDriving.ScarceFleet.weight mu lam m i := by
    have hsub : Finset.Icc (j+1) n ⊆ Finset.Icc 1 n := by
      intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
    calc ((n - j : ℕ) : ℝ) * TeleDriving.ScarceFleet.weight mu lam m n
        = ∑ _i ∈ Finset.Icc (j+1) n, TeleDriving.ScarceFleet.weight mu lam m n := by
          simp
      _ ≤ ∑ i ∈ Finset.Icc (j+1) n, TeleDriving.ScarceFleet.weight mu lam m i :=
          Finset.sum_le_sum (fun i hi => hwn i (by rw [Finset.mem_Icc] at hi; omega)
            (by rw [Finset.mem_Icc] at hi; omega))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i hi _ => (hwpos i (le_trans (Finset.mem_Icc.1 hi).2 hnm)).le)
  have hcast : ((n - j : ℕ) : ℝ) = (n:ℝ) - j := by
    rw [Nat.cast_sub hjn.le]
  rw [hcast] at hsum
  have hd : 0 < (n:ℝ) - j := by
    have : (j:ℝ) < n := by exact_mod_cast hjn
    linarith
  have hwn0 := hwpos n hnm
  rw [div_lt_div_iff₀ hden hd]
  nlinarith

end TeleDriving.AmpleFleet

theorem solution (mu : ℕ → ℝ → ℝ) (s lam : ℝ) (mbar m : ℕ) (hA1 : TeleDriving.ScarceFleet.Assumption1 mu s)
    (hA2 : TeleDriving.ScarceFleet.Assumption2 mu mbar) (hsize : TeleDriving.ScarceFleet.StandingSize mu s mbar m lam)
    (hreg : TeleDriving.ScarceFleet.IsSupplyRich mu lam m) (q3 : ℝ)
    (hq3 : q3 ∈ Set.Icc (1 : ℝ) m ∧ TeleDriving.ScarceFleet.rho mu lam m q3 = 1 ∧
      ∀ q ∈ Set.Icc (1 : ℝ) m, (TeleDriving.ScarceFleet.rho mu lam m q < 1 ↔ q3 < q)) :
    ∀ n : ℕ, n ∈ Set.Icc 1 m → q3 < (n : ℝ) →
      TeleDriving.ScarceFleet.piMN mu lam m n n < 1 / ((n : ℝ) - (⌊q3⌋₊ : ℝ)) :=
  TeleDriving.AmpleFleet.main mu s lam mbar m hA1 hA2 hsize hreg q3 hq3
