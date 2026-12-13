-- Prove2me | solution 2 for Kyprianou.Ch03.levy_pastIncs_indep_successive_future
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:14:03.809431+00:00
-- url     : https://prove2.me/submissions/abeb17c8-4ae5-4991-99a6-8a46c157a2e8

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

theorem w14_Kyprianou_Ch03_levy_pastIncs_indep_successive_future_aux
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (τ : NNReal)
    (k : ℕ) (e : Fin (k + 1) → NNReal) (helast : e (Fin.last k) = τ)
    (m : ℕ) (lags : Fin (m + 1) → NNReal) (h0 : lags 0 = 0)
    (hXmeas : ∀ t : NNReal, Measurable (X t))
    (hSplit :
      let n := k + m
      let times : Fin (n + 1) → NNReal := fun i =>
        if h : (i : ℕ) ≤ k then e ⟨i, Nat.lt_succ_of_le h⟩
        else τ + lags ⟨(i : ℕ) - k, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.lt_succ_iff.mp i.is_lt))⟩
      let S : Finset (Fin n) := Finset.univ.map (Fin.castAddEmb m : Fin k ↪ Fin n)
      let T : Finset (Fin n) := Finset.univ.map (Fin.natAddEmb k : Fin m ↪ Fin n)
      IndepFun
        (fun ω (i : S) => X (times i.1.succ) ω - X (times i.1.castSucc) ω)
        (fun ω (i : T) => X (times i.1.succ) ω - X (times i.1.castSucc) ω)
        P) :
    IndepFun
      (fun ω (j : Fin k) => X (e j.succ) ω - X (e j.castSucc) ω)
      (fun ω (i : Fin m) => X (τ + lags i.succ) ω - X (τ + lags i.castSucc) ω)
      P := by
  extract_lets n times S T at hSplit
  have hS : ∀ j : Fin k, Fin.castAdd m j ∈ S := fun j => by simp [S]
  have hT : ∀ i : Fin m, Fin.natAdd k i ∈ T := fun i => by simp [T]
  have h := hSplit.comp
    (φ := fun (y : S → ℝ) (j : Fin k) => y ⟨Fin.castAdd m j, hS j⟩)
    (ψ := fun (y : T → ℝ) (i : Fin m) => y ⟨Fin.natAdd k i, hT i⟩)
    (measurable_pi_lambda _ fun j => measurable_pi_apply _)
    (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  have e1 : ∀ j : Fin k, times (Fin.castAdd m j).succ = e j.succ := by
    intro j
    have : ((Fin.castAdd m j).succ : ℕ) ≤ k := by simp
    simp only [times, dif_pos this]
    congr 1
  have e2 : ∀ j : Fin k, times (Fin.castAdd m j).castSucc = e j.castSucc := by
    intro j
    have : ((Fin.castAdd m j).castSucc : ℕ) ≤ k := by simp
    simp only [times, dif_pos this]
    congr 1
  have e3 : ∀ i : Fin m, times (Fin.natAdd k i).succ = τ + lags i.succ := by
    intro i
    have : ¬ ((Fin.natAdd k i).succ : ℕ) ≤ k := by simp
    simp only [times, dif_neg this]
    congr 2
    ext
    simp
    omega
  have e4 : ∀ i : Fin m, times (Fin.natAdd k i).castSucc = τ + lags i.castSucc := by
    intro i
    by_cases hi : (i : ℕ) = 0
    · have : ((Fin.natAdd k i).castSucc : ℕ) ≤ k := by simp [hi]
      simp only [times, dif_pos this]
      have hi' : i.castSucc = 0 := by ext; simp [hi]
      rw [hi', h0, add_zero, ← helast]
      congr 1
      ext
      simp [hi]
    · have : ¬ ((Fin.natAdd k i).castSucc : ℕ) ≤ k := by simp; omega
      simp only [times, dif_neg this]
      congr 2
      ext
      simp
  convert h using 1
  · funext ω j
    simp only [Function.comp, e1, e2]
  · funext ω i
    simp only [Function.comp, e3, e4]

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (τ : NNReal)
    (k : ℕ) (e : Fin (k + 1) → NNReal) (he0 : e 0 = 0) (he_mono : Monotone e)
    (helast : e (Fin.last k) = τ) (he_le : ∀ i, e i ≤ τ)
    (m : ℕ) (lags : Fin (m + 1) → NNReal) (hlags : Monotone lags) (h0 : lags 0 = 0)
    (hXmeas : ∀ t : NNReal, Measurable (X t)) :
    IndepFun
      (fun ω (j : Fin k) => X (e j.succ) ω - X (e j.castSucc) ω)
      (fun ω (i : Fin m) => X (τ + lags i.succ) ω - X (τ + lags i.castSucc) ω)
      P := by
  refine w14_Kyprianou_Ch03_levy_pastIncs_indep_successive_future_aux P X τ k e helast m lags h0 hXmeas ?_
  intro n times S T
  have hmono : Monotone times := by
    intro i j hij
    have hij' : (i : ℕ) ≤ j := hij
    by_cases hj : (j : ℕ) ≤ k
    · have hi : (i : ℕ) ≤ k := hij'.trans hj
      simp only [times, dif_pos hi, dif_pos hj]
      exact he_mono hij'
    · by_cases hi : (i : ℕ) ≤ k
      · simp only [times, dif_pos hi, dif_neg hj]
        exact (he_le _).trans le_self_add
      · simp only [times, dif_neg hi, dif_neg hj]
        refine add_le_add_right (hlags ?_) τ
        show (i : ℕ) - k ≤ (j : ℕ) - k
        omega
  have hind := hX.indep_increments n times hmono
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [S, T, Finset.mem_map, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hx'
    have : (k + (b : ℕ)) = (a : ℕ) := congrArg Fin.val hb
    omega
  exact hind.indepFun_finset S T hdisj
    (fun i => (hXmeas _).sub (hXmeas _))
