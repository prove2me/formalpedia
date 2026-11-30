-- Prove2me | solution 1 for LefebvreVariations.lonely_runner_tao_inductive_core
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:53:45.692134+00:00
-- url     : https://prove2.me/submissions/b73a4426-e878-4230-8f4c-3a295539f602
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_95.hex_4b.Thm_LonelyRunnerConjecture_mss_finite_checking

set_option autoImplicit false

open LonelyRunnerConjecture

/-- The cutoff in Theorem A of Malikiosis–Santos–Schymura fits inside
Tao's search range with the explicit constant one. -/
private lemma cutoff_le (n : ℕ) (hn : 1 ≤ n) :
    Nat.choose (n + 1) 2 ^ (n - 1) ≤ n ^ (n ^ 2) := by
  have hbase : Nat.choose (n + 1) 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right, Nat.add_one_sub_one]
    have h : (n + 1) * n ≤ 2 * n ^ 2 := by
      nlinarith [Nat.mul_le_mul_right n hn]
    omega
  have hexp : 2 * (n - 1) ≤ n ^ 2 := by
    cases n with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one]; nlinarith [Nat.zero_le (m ^ 2)]
  calc
    Nat.choose (n + 1) 2 ^ (n - 1) ≤ (n ^ 2) ^ (n - 1) := Nat.pow_le_pow_left hbase _
    _ = n ^ (2 * (n - 1)) := (pow_mul n 2 (n - 1)).symm
    _ ≤ n ^ (n ^ 2) := Nat.pow_le_pow_right hn hexp

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ m : ℕ, m < n → LRC m) →
      (∀ v : Fin n → ℕ, (∀ i, 0 < v i) → Function.Injective v →
        (∀ i, (v i : ℝ) ≤ (n : ℝ) ^ (C * (n : ℝ) ^ 2)) →
        ∃ t : ℝ, ∀ i, (1 : ℝ) / (n + 1 : ℝ) ≤ distToNearestInt (t * (v i : ℝ))) →
      LRC n := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro n hn hprev hbounded S hcard hpos
  classical
  let v := S.orderEmbOfFin hcard
  let g := Finset.univ.gcd (fun i => v i)
  let w : Fin n → ℕ := fun i => v i / g
  have hvpos (i : Fin n) : 0 < v i := hpos _ (S.orderEmbOfFin_mem hcard i)
  have hdvd (i : Fin n) : g ∣ v i := Finset.gcd_dvd (f := fun j => v j) (Finset.mem_univ i)
  let j : Fin n := ⟨0, hn⟩
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (hdvd j) (hvpos j)
  have hscale (i : Fin n) : w i * g = v i := Nat.div_mul_cancel (hdvd i)
  have hwpos (i : Fin n) : 0 < w i := Nat.div_pos (Nat.le_of_dvd (hvpos i) (hdvd i)) hg
  have hwinj : Function.Injective w := by
    intro a b hab
    exact v.injective ((hscale a).symm.trans ((congrArg (· * g) hab).trans (hscale b)))
  have hwgcd : Finset.univ.gcd w = 1 :=
    Finset.gcd_div_eq_one (f := fun i => v i) (Finset.mem_univ j) (hvpos j).ne'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ i, (1 : ℝ) / (n + 1 : ℝ) ≤ distToNearestInt (t * (w i : ℝ)) := by
    by_cases hlarge : Nat.choose (n + 1) 2 ^ (n - 1) <
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset, A.gcd w
    · exact mss_finite_checking n hn (hprev (n - 1) (by omega)) w hwpos hwgcd hlarge
    · apply hbounded w hwpos hwinj
      intro i
      have hsingle : w i ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset, A.gcd w := by
        have hmem : ({i} : Finset (Fin n)) ∈ Finset.univ.powerset := by simp
        simpa using (Finset.single_le_sum (f := fun A : Finset (Fin n) => A.gcd w)
          (fun A _ => Nat.zero_le _) hmem)
      have hnat := hsingle.trans ((le_of_not_gt hlarge).trans (cutoff_le n hn))
      rw [one_mul, ← Nat.cast_pow, Real.rpow_natCast]
      exact_mod_cast hnat
  refine ⟨t / g, ?_⟩
  intro s hs
  obtain ⟨i, rfl⟩ : s ∈ Set.range v := by simpa [v] using hs
  have hscaleR : (w i : ℝ) * (g : ℝ) = (v i : ℝ) := by exact_mod_cast hscale i
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have heq : t / g * (v i : ℝ) = t * (w i : ℝ) := by rw [← hscaleR]; field_simp
  rw [heq]
  exact ht i
