-- Prove2me | solution 1 for FewExperts.lemma_2_hedge
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:06:25.528109+00:00
-- url     : https://prove2.me/submissions/0f53a388-db0a-4299-9425-a3e378605ac7

import Mathlib
import Definitions.hex_f2.hex_01.Def_FewExperts_hedgeWeights

open FewExperts

namespace FewExpertsAux

theorem exp_le (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : Real.exp z ≤ 1 + z + z ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := z) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.mp h).2
  linarith

theorem pot (n T : ℕ) (x : Fin n → ℕ → ℝ)
    (hx : ∀ j t, 1 ≤ t → t ≤ T → x j t ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∀ t, t ≤ T → ∑ k : Fin n, Real.exp (η * ∑ u ∈ Finset.Ico 1 (t + 1), x k u) ≤
      n * Real.exp (η * ∑ u ∈ Finset.Icc 1 t, hedgeGain η x u + η ^ 2 * t) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ,
        ∀ k, e k = Real.exp (η * ∑ u ∈ Finset.Ico 1 (t + 1), x k u) := ⟨_, fun _ => rfl⟩
    have hepos : ∀ k, 0 < e k := fun k => by rw [he]; exact Real.exp_pos _
    simp_rw [← he] at ih'
    have hg : (∑ k, e k) * hedgeGain η x (t + 1) = ∑ k, e k * x k (t + 1) := by
      simp only [hedgeGain, hedgeAt, hedgeWeights]
      simp_rw [← he]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · have hW : 0 < ∑ k, e k :=
          Finset.sum_pos (fun k _ => hepos k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        field_simp
    have step : ∀ k, Real.exp (η * ∑ u ∈ Finset.Ico 1 (t + 1 + 1), x k u) ≤
        e k * (1 + η * x k (t + 1) + η ^ 2) := by
      intro k
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, Real.exp_add, ← he]
      have hxk := hx k (t + 1) (by omega) ht
      have hz0 : 0 ≤ η * x k (t + 1) := mul_nonneg h0 hxk.1
      have hz1 : η * x k (t + 1) ≤ 1 := by nlinarith [hxk.2, hxk.1]
      have h2 := exp_le _ hz0 hz1
      have h3 : (η * x k (t + 1)) ^ 2 ≤ η ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg η) (pow_le_one₀ hxk.1 hxk.2)
      exact mul_le_mul_of_nonneg_left (by linarith) (hepos k).le
    have hsplit : ∑ k, e k * (1 + η * x k (t + 1) + η ^ 2) =
        (∑ k, e k) * (1 + η * hedgeGain η x (t + 1) + η ^ 2) := by
      have : ∑ k, e k * (1 + η * x k (t + 1) + η ^ 2) =
          (∑ k, e k) * (1 + η ^ 2) + η * ∑ k, e k * x k (t + 1) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [this, ← hg]
      ring
    calc ∑ k, Real.exp (η * ∑ u ∈ Finset.Ico 1 (t + 1 + 1), x k u)
        ≤ ∑ k, e k * (1 + η * x k (t + 1) + η ^ 2) := Finset.sum_le_sum fun k _ => step k
      _ = (∑ k, e k) * (1 + η * hedgeGain η x (t + 1) + η ^ 2) := hsplit
      _ ≤ (∑ k, e k) * Real.exp (η * hedgeGain η x (t + 1) + η ^ 2) :=
          mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (η * hedgeGain η x (t + 1) + η ^ 2)])
            (Finset.sum_nonneg fun k _ => (hepos k).le)
      _ ≤ (n * Real.exp (η * ∑ u ∈ Finset.Icc 1 t, hedgeGain η x u + η ^ 2 * t)) *
            Real.exp (η * hedgeGain η x (t + 1) + η ^ 2) :=
          mul_le_mul_of_nonneg_right ih' (Real.exp_pos _).le
      _ = n * Real.exp (η * ∑ u ∈ Finset.Icc 1 (t + 1), hedgeGain η x u +
            η ^ 2 * ((t + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, Finset.sum_Icc_succ_top (by omega)]
          congr 2
          push_cast
          ring

end FewExpertsAux

theorem solution (n T : ℕ) (x : Fin n → ℕ → ℝ)
    (hx : ∀ j t, 1 ≤ t → t ≤ T → x j t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ t ≤ T, ∀ j, ∑ u ∈ Finset.Icc 1 t, x j u - ∑ u ∈ Finset.Icc 1 t, hedgeGain (hedgeRate n T) x u ≤
        2 * Real.sqrt (T * Real.log n)) ∧
    (∀ (η c : ℝ) (X : Fin n → ℝ), hedgeWeights η (fun j => X j + c) = hedgeWeights η X) := by
  constructor
  · intro t ht j
    have hn : 0 < n := Fin.pos j
    obtain ⟨η, hη⟩ : ∃ η, η = hedgeRate n T := ⟨_, rfl⟩
    rw [← hη]
    obtain ⟨L, hL⟩ : ∃ L, L = Real.log n := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_natCast_nonneg n
    have hηdef : η = Real.sqrt (L / T) := by rw [hη, hL, hedgeRate]
    rw [← hL]
    have hS : ∑ u ∈ Finset.Icc 1 t, x j u ≤ t := by
      calc ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 t, (1 : ℝ) :=
            Finset.sum_le_sum fun u hu =>
              (hx j u (Finset.mem_Icc.mp hu).1 (by have := (Finset.mem_Icc.mp hu).2; omega)).2
        _ = t := by simp
    have hG : 0 ≤ ∑ u ∈ Finset.Icc 1 t, hedgeGain η x u := by
      apply Finset.sum_nonneg
      intro u hu
      rw [Finset.mem_Icc] at hu
      unfold hedgeGain
      apply Finset.sum_nonneg
      intro k _
      apply mul_nonneg
      · unfold hedgeAt hedgeWeights
        positivity
      · exact (hx k u hu.1 (by omega)).1
    rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · subst hT0
      have ht0 : t = 0 := by omega
      subst ht0
      simp
    have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
    rcases le_or_gt L T with hLT | hLT
    · rcases eq_or_lt_of_le hL0 with hLz | hLpos
      · have hn1 : n = 1 := by
          have h := hLz.symm
          rw [hL] at h
          rcases Real.log_eq_zero.mp h with h | h | h
          · have : n = 0 := by exact_mod_cast h
            omega
          · exact_mod_cast h
          · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
        subst hn1
        have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        have hgain : ∀ u, hedgeGain η x u = x 0 u := by
          intro u
          simp [hedgeGain, hedgeAt, hedgeWeights, Fin.sum_univ_one]
        simp_rw [hgain]
        rw [sub_self]
        positivity
      · have hη2 : η ^ 2 = L / T := by rw [hηdef, Real.sq_sqrt (by positivity)]
        have hη0 : 0 < η := by rw [hηdef]; exact Real.sqrt_pos.mpr (by positivity)
        have hη1 : η ≤ 1 := by
          have h : η ^ 2 ≤ 1 := by rw [hη2, div_le_one hTr]; exact hLT
          by_contra hc
          push_neg at hc
          nlinarith
        have hpot := FewExpertsAux.pot n T x hx η hη0.le hη1 t ht
        have hsingle : Real.exp (η * ∑ u ∈ Finset.Ico 1 (t + 1), x j u) ≤
            ∑ k, Real.exp (η * ∑ u ∈ Finset.Ico 1 (t + 1), x k u) :=
          Finset.single_le_sum (f := fun k => Real.exp (η * ∑ u ∈ Finset.Ico 1 (t + 1), x k u))
            (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ j)
        have hIco : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := by
          ext u
          simp only [Finset.mem_Ico, Finset.mem_Icc]
          omega
        rw [hIco] at hsingle hpot
        have hnexp : (n : ℝ) = Real.exp L := by rw [hL, Real.exp_log (by exact_mod_cast hn)]
        rw [hnexp, ← Real.exp_add] at hpot
        have h5 := Real.exp_le_exp.mp (hsingle.trans hpot)
        have hLe : L = η ^ 2 * T := by rw [hη2, div_mul_cancel₀ _ hTr.ne']
        have h6 : η ^ 2 * t ≤ L :=
          calc η ^ 2 * t ≤ η ^ 2 * T := mul_le_mul_of_nonneg_left htT (sq_nonneg η)
            _ = L := hLe.symm
        have h7 : η * (∑ u ∈ Finset.Icc 1 t, x j u - ∑ u ∈ Finset.Icc 1 t, hedgeGain η x u) ≤
            η * (2 * η * T) := by
          have e1 : η * (2 * η * (T : ℝ)) = 2 * (η ^ 2 * T) := by ring
          rw [mul_sub, e1]
          linarith
        have h8 := le_of_mul_le_mul_left h7 hη0
        have hsq : Real.sqrt (T * L) = η * T := by
          rw [hLe, show (T : ℝ) * (η ^ 2 * T) = (η * T) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        rw [hsq]
        linarith
    · have h1 : (T : ℝ) ≤ Real.sqrt (T * L) :=
        calc (T : ℝ) = Real.sqrt (T * T) := (Real.sqrt_mul_self hTr.le).symm
          _ ≤ Real.sqrt (T * L) := Real.sqrt_le_sqrt (by nlinarith)
      linarith
  · intro η c X
    funext j
    simp only [hedgeWeights, mul_add, Real.exp_add]
    rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']
