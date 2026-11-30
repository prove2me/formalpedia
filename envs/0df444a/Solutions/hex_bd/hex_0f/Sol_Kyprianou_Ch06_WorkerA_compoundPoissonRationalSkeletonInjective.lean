-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.compoundPoissonRationalSkeletonInjective
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:31:05.112702+00:00
-- url     : https://prove2.me/submissions/59895194-e547-4f2e-9ad3-5299d8a01d5d

import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Definitions.hex_c3.hex_4d.Def_levy_foundations_piecewisePath
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
open Filter Set
open scoped NNReal
set_option autoImplicit false

/-- The jump count equals the number of arrivals known to precede a given time. -/
theorem cp_count_eq (T : Nat → Real) (hT : StrictMono T)
    (hTop : Tendsto T atTop atTop) (n : Nat) (q : Real)
    (hl : ∀ j < n, T j ≤ q) (hu : q < T n) :
    LevyFoundations.jumpCount T q = n := by
  apply le_antisymm
  · by_contra! h
    exact (not_le_of_gt hu) ((levy_foundations_jumpCountLtIff T hT hTop n q).mp h)
  · by_contra! h
    have hh := hl (LevyFoundations.jumpCount T q) h
    exact (lt_irrefl _) ((levy_foundations_jumpCountLtIff T hT hTop _ q).mpr hh)

/-- A first mismatching arrival would expose a nonzero mark at a rational observation. -/
theorem cp_not_earlier (T U Y Z : Nat → Real)
    (hT : StrictMono T) (hU : StrictMono U)
    (hTop : Tendsto T atTop atTop) (hUtop : Tendsto U atTop atTop)
    (hT0 : 0 < T 0) (hY : ∀ j, Y j ≠ 0)
    (he : ∀ q : ℚ, 0 ≤ (q : Real) →
      LevyFoundations.piecewisePath 0 0 T Y (q : Real) =
        LevyFoundations.piecewisePath 0 0 U Z (q : Real))
    (n : Nat) (hp : ∀ j < n, T j = U j ∧ Y j = Z j) :
    ¬ T n < U n := by
  intro h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min h (hT (Nat.lt_succ_self n)))
  have hqU := (lt_min_iff.mp hq').1
  have hqT := (lt_min_iff.mp hq').2
  have hcT := cp_count_eq T hT hTop (n+1) (q : Real)
    (fun j hj => ((hT.monotone (Nat.le_of_lt_succ hj)).trans hq.le)) hqT
  have hcU := cp_count_eq U hU hUtop n (q : Real) (fun j hj => by
    rw [← (hp j hj).1]
    exact (hT hj).le.trans hq.le) hqU
  have hpos : 0 ≤ (q : Real) := ((hT0.trans_le (hT.monotone (Nat.zero_le n))).trans hq).le
  have hh := he q hpos
  simp only [LevyFoundations.piecewisePath,zero_mul,add_zero,zero_add,hcT,hcU,
    Finset.sum_range_succ] at hh
  have hs : ∑ j ∈ Finset.range n, Y j = ∑ j ∈ Finset.range n, Z j :=
    Finset.sum_congr rfl (fun j hj => (hp j (Finset.mem_range.mp hj)).2)
  exact hY n (by linarith)

/-- The countable rational skeleton uniquely identifies every nonzero compound Poisson driver. -/
theorem solution (T U Y Z : Nat → Real)
    (hT : StrictMono T) (hU : StrictMono U)
    (hTop : Tendsto T atTop atTop) (hUtop : Tendsto U atTop atTop)
    (hT0 : 0 < T 0) (hU0 : 0 < U 0)
    (hY : ∀ j, Y j ≠ 0) (hZ : ∀ j, Z j ≠ 0)
    (he : ∀ q : ℚ, 0 ≤ (q : Real) →
      LevyFoundations.piecewisePath 0 0 T Y (q : Real) =
        LevyFoundations.piecewisePath 0 0 U Z (q : Real)) :
    T = U ∧ Y = Z := by
  have hall (n : Nat) : T n = U n ∧ Y n = Z n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hTU : T n = U n := le_antisymm
        (le_of_not_gt (cp_not_earlier U T Z Y hU hT hUtop hTop hU0 hZ
          (fun q hq => (he q hq).symm) n (fun j hj => ⟨(ih j hj).1.symm,(ih j hj).2.symm⟩)))
        (le_of_not_gt (cp_not_earlier T U Y Z hT hU hTop hUtop hT0 hY he n ih))
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
        (lt_min (hT (Nat.lt_succ_self n)) (hTU.symm ▸ hU (Nat.lt_succ_self n)))
      have hcT := cp_count_eq T hT hTop (n+1) (q : Real)
        (fun j hj => (hT.monotone (Nat.le_of_lt_succ hj)).trans hq.le) (lt_min_iff.mp hq').1
      have hcU := cp_count_eq U hU hUtop (n+1) (q : Real) (fun j hj => by
        exact (hU.monotone (Nat.le_of_lt_succ hj)).trans (hTU ▸ hq.le))
        (lt_min_iff.mp hq').2
      have hpos : 0 ≤ (q : Real) := ((hT0.trans_le (hT.monotone (Nat.zero_le n))).trans hq).le
      have hh := he q hpos
      simp only [LevyFoundations.piecewisePath,zero_mul,add_zero,zero_add,hcT,hcU,
        Finset.sum_range_succ] at hh
      have hs : ∑ j ∈ Finset.range n, Y j = ∑ j ∈ Finset.range n, Z j :=
        Finset.sum_congr rfl (fun j hj => (ih j (Finset.mem_range.mp hj)).2)
      exact ⟨hTU,by linarith⟩
  exact ⟨funext (fun n => (hall n).1),funext (fun n => (hall n).2)⟩
