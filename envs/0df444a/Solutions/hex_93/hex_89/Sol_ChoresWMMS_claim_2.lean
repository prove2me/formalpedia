-- Prove2me | solution 1 for ChoresWMMS.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:58:35.150733+00:00
-- url     : https://prove2.me/submissions/7569b69a-372a-4bc2-8ede-17e996ca8be6

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C2

open Finset

/-- Two dyadic fractions `x = ω/2^p ≤ y = ω/2^q` of `ω > 0`: `y = 2^s x`. -/
theorem dyadic_mul (ω x y : ℝ) (hω : 0 < ω) (p q : ℕ) (hx : x = ω / 2 ^ p) (hy : y = ω / 2 ^ q)
    (hxy : x ≤ y) : ∃ s : ℕ, y = 2 ^ s * x := by
  have hqp : q ≤ p := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ p < 2 ^ q := pow_lt_pow_right₀ (by norm_num) h
    rw [hx, hy] at hxy
    have := (div_le_div_iff_of_pos_left hω (by positivity) (by positivity)).mp hxy
    linarith
  refine ⟨p - q, ?_⟩
  rw [hx, hy]
  have : (2 : ℝ) ^ p = 2 ^ (p - q) * 2 ^ q := by rw [← pow_add]; congr 1; omega
  rw [this]; field_simp

theorem cost_succ {n m : ℕ} (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (a : Fin n) (h : ℕ) (hh : h < m) :
    I.cost a (bundleAfter own (h + 1) a) = I.cost a (bundleAfter own h a) +
      (if own ⟨h, hh⟩ = some a then I.v a ⟨h, hh⟩ else 0) := by
  unfold Instance.cost bundleAfter
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ e : Fin m, (if e.val + 1 ≤ h + 1 ∧ own e = some a then I.v a e else 0) =
      (if e.val + 1 ≤ h ∧ own e = some a then I.v a e else 0) +
        (if e = ⟨h, hh⟩ then (if own e = some a then I.v a e else 0) else 0) := by
    intro e
    by_cases he : e = ⟨h, hh⟩
    · subst he; simp
    · have hne : e.val ≠ h := fun h' => he (Fin.ext h')
      by_cases ho : own e = some a
      · simp only [ho, and_true, he, if_false, add_zero]
        congr 1
        apply propext; omega
      · simp [ho, he]
  rw [Finset.sum_congr rfl (fun e _ => this e), Finset.sum_add_distrib]
  simp

theorem claim_2_core {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) (a : Fin n) :
    ∀ h, h ≤ m → I.cost a (bundleAfter own h a) ≤ 3 * I.w a ∧
      ∀ e : Fin m, h ≤ e.val → I.v a e ≤ I.w a →
        ∃ K : ℕ, 3 * I.w a - I.cost a (bundleAfter own h a) = K * I.v a e := by
  obtain ⟨⟨hw, hv⟩, -, -, hwd, -, hvd, hido, -⟩ := hI
  have hω : 0 < I.w 0 := hw 0
  intro h
  induction h with
  | zero =>
    intro _
    have h0 : I.cost a (bundleAfter own 0 a) = 0 := by
      unfold Instance.cost bundleAfter; simp
    rw [h0]
    refine ⟨by linarith [hw a], fun e _ hle => ?_⟩
    obtain ⟨p, hp⟩ := hvd a e
    obtain ⟨q, hq⟩ := hwd a
    obtain ⟨s, hs⟩ := dyadic_mul (I.w 0) _ _ hω p q hp hq hle
    exact ⟨3 * 2 ^ s, by rw [hs]; push_cast; ring⟩
  | succ h ih =>
    intro hhm
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hh : h < m := by omega
    rw [cost_succ I own a h hh]
    by_cases ho : own ⟨h, hh⟩ = some a
    · rw [if_pos ho]
      -- a was active
      have hact : a ∈ activeSet I own ⟨h, hh⟩ := by
        rcases hrun ⟨h, hh⟩ with ⟨_, hnone⟩ | ⟨b, hb, hob, _, _⟩
        · rw [hnone] at ho; exact absurd ho (by simp)
        · rw [hob] at ho; cases ho; exact hb
      simp only [activeSet, mem_filter, mem_univ, true_and] at hact
      obtain ⟨hlt, hle⟩ := hact
      obtain ⟨K, hK⟩ := ih2 ⟨h, hh⟩ le_rfl hle
      have hvpos : 0 < I.v a ⟨h, hh⟩ := by
        obtain ⟨p, hp⟩ := hvd a ⟨h, hh⟩; rw [hp]; positivity
      have hK1 : 1 ≤ K := by
        by_contra hK0
        have : K = 0 := by omega
        rw [this] at hK; simp at hK; linarith
      refine ⟨?_, fun e he hle' => ?_⟩
      · have : (0 : ℝ) ≤ (K - 1 : ℕ) * I.v a ⟨h, hh⟩ := by positivity
        have hc : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hK1]; simp
        rw [hc] at this
        linarith
      · have hmono : I.v a e ≤ I.v a ⟨h, hh⟩ := hido a (show (⟨h, hh⟩ : Fin m) ≤ e from by
          rw [Fin.le_def]; simp only; omega)
        obtain ⟨p, hp⟩ := hvd a e
        obtain ⟨q, hq⟩ := hvd a ⟨h, hh⟩
        obtain ⟨s, hs⟩ := dyadic_mul (I.w 0) _ _ hω p q hp hq hmono
        refine ⟨(K - 1) * 2 ^ s, ?_⟩
        have hc : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hK1]; simp
        push_cast [hc]
        rw [hs] at hK ⊢
        linarith
    · rw [if_neg ho, add_zero]
      exact ⟨ih1, fun e he hle' => ih2 e (by omega) hle'⟩

theorem claim_2_main {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) (a : Fin n) :
    I.cost a (bundleAfter own m a) ≤ 3 * I.w a :=
  (claim_2_core I hI own hrun a m le_rfl).1

end ChoresWMMS.C2

open ChoresWMMS

theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) (a : Fin n) :
    I.cost a (bundleAfter own m a) ≤ 3 * I.w a :=
  C2.claim_2_main I hI own hrun a
