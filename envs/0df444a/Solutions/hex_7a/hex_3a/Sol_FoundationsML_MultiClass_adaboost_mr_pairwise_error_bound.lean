-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_pairwise_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:28:40.836543+00:00
-- url     : https://prove2.me/submissions/77ccdc9e-a4ac-4da0-9c7e-4fa6010e0bea

import Theorems.hex_70.hex_7d.Thm_FoundationsML_Ranking_rankboost_empirical_error_bound
import Definitions.hex_60.hex_14.Def_FoundationsML_MultiClass_AdaBoostMR

open FoundationsML.Ranking FoundationsML.MultiClass

theorem solution {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (T : ℕ) (h : ℕ → X × Fin (k + 1) → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, 0 < MREpsPlus S y h t ∧ 0 < MREpsMinus S y h t) :
    MRPairError S y (MREnsemble S y h T) ≤
      Real.exp (-2 * ∑ t ∈ Finset.range T, ((MREpsPlus S y h t - MREpsMinus S y h t) / 2) ^ 2) := by
  set e : Fin m × Fin k ≃ Fin (m * k) := finProdFinEquiv with he
  set S1 : Fin (m * k) → X × Fin (k + 1) :=
    fun j => (S (e.symm j).1, (y (e.symm j).1).succAbove (e.symm j).2) with hS1
  set S2 : Fin (m * k) → X × Fin (k + 1) := fun j => (S (e.symm j).1, y (e.symm j).1) with hS2
  set yr : Fin (m * k) → ℝ := fun _ => 1 with hyr
  set h' : ℕ → X × Fin (k + 1) → ℝ := fun t z => (h t z + 1) / 2 with hh'
  have hdiff : ∀ t j, yr j * (h' t (S2 j) - h' t (S1 j)) = MRDelta S y (h t) (e.symm j) / 2 := by
    intro t j; simp only [hyr, hh', hS1, hS2, MRDelta]; ring
  have hdiff' : ∀ t j, h' t (S2 j) - h' t (S1 j) = MRDelta S y (h t) (e.symm j) / 2 := by
    intro t j; simp only [hh', hS1, hS2, MRDelta]; ring
  have hW : ∀ (D : Fin m × Fin k → ℝ) (t : ℕ) (s : ℝ),
      RankBoostWeightedEps (fun j => D (e.symm j)) S1 S2 yr (h' t) s =
        MRWeighted D S y (h t) (2 * s) := by
    intro D t s
    unfold RankBoostWeightedEps MRWeighted
    have : ∀ j, (if yr j * (h' t (S2 j) - h' t (S1 j)) = s then (1 : ℝ) else 0) =
        (if MRDelta S y (h t) (e.symm j) = 2 * s then (1 : ℝ) else 0) := by
      intro j
      rw [hdiff]
      congr 1
      apply propext
      constructor <;> intro hq <;> linarith
    simp only [this]
    exact Equiv.sum_comp e.symm (fun p => D p *
      (if MRDelta S y (h t) p = 2 * s then (1 : ℝ) else 0))
  have hD : ∀ t, ∀ j, RankBoostDist S1 S2 yr h' t j = MRDist S y h t (e.symm j) := by
    intro t
    induction t with
    | zero => intro j; simp [RankBoostDist, MRDist, Nat.cast_mul]
    | succ t ih =>
      have hfun : RankBoostDist S1 S2 yr h' t = fun j => MRDist S y h t (e.symm j) := funext ih
      intro j
      simp only [RankBoostDist, MRDist]
      rw [hfun, hW, hW, hW]
      beta_reduce
      norm_num
      rw [hdiff']
      congr 2
      unfold RankBoostAlpha
      ring
  have hfunD : ∀ t, RankBoostDist S1 S2 yr h' t = fun j => MRDist S y h t (e.symm j) :=
    fun t => funext (hD t)
  have hEp : ∀ t, RankBoostEpsilonPlus S1 S2 yr h' t = MREpsPlus S y h t := by
    intro t; unfold RankBoostEpsilonPlus MREpsPlus; rw [hfunD, hW]; norm_num
  have hEm : ∀ t, RankBoostEpsilonMinus S1 S2 yr h' t = MREpsMinus S y h t := by
    intro t; unfold RankBoostEpsilonMinus MREpsMinus; rw [hfunD, hW]; norm_num
  have hens : ∀ j, RankBoostEnsemble S1 S2 yr h' T (S2 j) - RankBoostEnsemble S1 S2 yr h' T (S1 j) =
      MREnsemble S y h T (S (e.symm j).1, y (e.symm j).1) -
        MREnsemble S y h T (S (e.symm j).1, (y (e.symm j).1).succAbove (e.symm j).2) := by
    intro j
    unfold RankBoostEnsemble MREnsemble
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hEp, hEm]
    simp only [hh', hS1, hS2, RankBoostAlpha]
    ring
  have hErr : EmpiricalError S1 S2 yr (RankBoostEnsemble S1 S2 yr h' T) =
      MRPairError S y (MREnsemble S y h T) := by
    unfold EmpiricalError MRPairError
    rw [Nat.cast_mul]
    congr 1
    have : ∀ j, (if yr j ≠ 0 ∧ yr j * (RankBoostEnsemble S1 S2 yr h' T (S2 j) -
        RankBoostEnsemble S1 S2 yr h' T (S1 j)) ≤ 0 then (1 : ℝ) else 0) =
        (fun p : Fin m × Fin k => if MREnsemble S y h T (S p.1, y p.1) -
          MREnsemble S y h T (S p.1, (y p.1).succAbove p.2) ≤ 0 then (1 : ℝ) else 0) (e.symm j) := by
      intro j
      rw [hens]
      simp [hyr]
    rw [Finset.sum_congr rfl (fun j _ => this j)]
    exact Equiv.sum_comp e.symm (fun p : Fin m × Fin k => if MREnsemble S y h T (S p.1, y p.1) -
          MREnsemble S y h T (S p.1, (y p.1).succAbove p.2) ≤ 0 then (1 : ℝ) else 0)
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  have hyr' : ∀ j, yr j = 1 ∨ yr j = -1 := fun j => Or.inl rfl
  have hh'' : ∀ t < T, ∀ x, h' t x = 0 ∨ h' t x = 1 := by
    intro t ht x
    rcases hh t ht x with h1 | h1 <;> simp [hh', h1]
  have hne' : ∀ t < T, 0 < RankBoostEpsilonPlus S1 S2 yr h' t ∧
      0 < RankBoostEpsilonMinus S1 S2 yr h' t := by
    intro t ht; rw [hEp, hEm]; exact hne t ht
  have main := (rankboost_empirical_error_bound hmk S1 S2 yr hyr' T h' hh'' hne').1
  rw [hErr] at main
  simp only [hEp, hEm] at main
  exact main
