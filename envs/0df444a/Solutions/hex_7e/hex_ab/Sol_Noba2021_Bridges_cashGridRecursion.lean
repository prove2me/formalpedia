-- Prove2me | solution 1 for Noba2021.Bridges.cashGridRecursion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:04.741616+00:00
-- url     : https://prove2.me/submissions/4eb5cf5a-fa8e-43f3-9f9d-a445e039b2af

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ)
    (Y : ℕ → Ω → ℝ) (hY : Adapted F Y) (a : ℝ) (ha : 0 < a) :
    ∃ L R : ℕ → Ω → ℝ,
      Adapted F L ∧ Adapted F R ∧
      (∀ ω, Monotone (fun i => L i ω) ∧ Monotone (fun i => R i ω)) ∧
      (∀ ω, L 0 ω = max 0 (Y 0 ω-a) ∧ R 0 ω = max 0 (-Y 0 ω)) ∧
      (∀ i ω, Y i ω-L i ω+R i ω ∈ Icc 0 a) ∧
      ∀ i ω,
        L (i+1) ω-L i ω = max 0 (Y (i+1) ω-L i ω+R i ω-a) ∧
        R (i+1) ω-R i ω = max 0 (-(Y (i+1) ω-L i ω+R i ω)) ∧
        Y (i+1) ω-L (i+1) ω+R (i+1) ω =
          min a (max 0 (Y (i+1) ω-L i ω+R i ω)) := by
  let G : ℕ → Ω → ℝ × ℝ :=
    fun n => Nat.rec (fun ω => (max 0 (Y 0 ω-a),max 0 (-Y 0 ω)))
      (fun i A ω => let z := Y (i+1) ω-(A ω).1+(A ω).2
                    ((A ω).1 + max 0 (z-a),(A ω).2 + max 0 (-z))) n
  let L (n : ℕ) (ω : Ω) := (G n ω).1
  let R (n : ℕ) (ω : Ω) := (G n ω).2
  have hL (i : ℕ) (ω : Ω) :
      L (i+1) ω = L i ω + max 0 (Y (i+1) ω-L i ω+R i ω-a) := rfl
  have hR (i : ℕ) (ω : Ω) :
      R (i+1) ω = R i ω + max 0 (-(Y (i+1) ω-L i ω+R i ω)) := rfl
  have hclip (z : ℝ) : z-max 0 (z-a)+max 0 (-z) = min a (max 0 z) := by
    rcases lt_or_ge z 0 with hz | hz
    · simp [max_eq_left hz.le,max_eq_left (show z-a ≤ 0 by linarith),
        max_eq_right (neg_nonneg.mpr hz.le),min_eq_right ha.le]
    · rcases le_or_gt z a with h | h
      · simp [max_eq_right hz,max_eq_left (sub_nonpos.mpr h),min_eq_right h,
          max_eq_left (neg_nonpos.mpr hz)]
      · simp [max_eq_right hz,max_eq_right (sub_nonneg.mpr h.le),min_eq_left h.le,
          max_eq_left (neg_nonpos.mpr hz)]
  have had (n : ℕ) : Measurable[F n] (L n) ∧ Measurable[F n] (R n) := by
    induction n with
    | zero =>
      exact ⟨measurable_const.max ((hY 0).sub measurable_const),measurable_const.max ((hY 0).neg)⟩
    | succ i ih =>
      have hiL := ih.1.mono (F.mono (Nat.le_succ i)) le_rfl
      have hiR := ih.2.mono (F.mono (Nat.le_succ i)) le_rfl
      have hz := ((hY (i+1)).sub hiL).add hiR
      constructor
      · rw [funext (hL i)]
        exact hiL.add (measurable_const.max (hz.sub measurable_const))
      · rw [funext (hR i)]
        exact hiR.add (measurable_const.max hz.neg)
  have hc : ∀ i ω, Y (i+1) ω-L (i+1) ω+R (i+1) ω =
      min a (max 0 (Y (i+1) ω-L i ω+R i ω)) := by
    intro i ω
    rw [hL,hR,← hclip]
    ring
  refine ⟨L,R,fun i => (had i).1,fun i => (had i).2,fun ω => ⟨?_,?_⟩,
    fun _ => ⟨rfl,rfl⟩,?_,fun i ω => ⟨?_,?_,hc i ω⟩⟩
  · apply monotone_nat_of_le_succ
    intro i
    rw [hL]
    exact le_add_of_nonneg_right (le_max_left _ _)
  · apply monotone_nat_of_le_succ
    intro i
    rw [hR]
    exact le_add_of_nonneg_right (le_max_left _ _)
  · intro i ω
    cases i with
    | zero =>
      change Y 0 ω-max 0 (Y 0 ω-a)+max 0 (-Y 0 ω) ∈ _
      rw [hclip]
      exact ⟨le_min ha.le (le_max_left _ _),min_le_left _ _⟩
    | succ i =>
      rw [hc i ω]
      exact ⟨le_min ha.le (le_max_left _ _),min_le_left _ _⟩
  · rw [hL]; ring
  · rw [hR]; ring
