-- Prove2me | solution 1 for Makespan3.history_optimal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T23:16:25.885022+00:00
-- url     : https://prove2.me/submissions/6442ee43-30d8-4646-b66a-ec264aa4d4b7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_21.hex_29.Thm_Makespan3_four_job_lower
import Theorems.hex_a5.hex_f0.Thm_Makespan3_six_job_lower
import Theorems.hex_29.hex_bc.Thm_Makespan3_three_job_lower
import Theorems.hex_44.hex_17.Thm_Makespan3_eight_job_lower
import Theorems.hex_99.hex_d4.Thm_Makespan3_upper
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open Makespan3

namespace Makespan3.HistoryOptimalProof

theorem forced_le_strict (r : LockRule) (q ρ : ℝ) (hF : ForcedLower r q)
    (hS : StrictBound r ρ) : q ≤ ρ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, I, T, hI, hT, ⟨es, hes⟩, hbad⟩ := hF ρ hlt
  obtain ⟨e, he, hfin⟩ := hbad es hes
  have := hS.2 n I hI T hT es hes e he
  linarith

theorem forced_mono (r : LockRule) (q q' : ℝ) (hF : ForcedLower r q) (h : q' ≤ q) :
    ForcedLower r q' := fun ρ hρ => hF ρ (lt_of_lt_of_le hρ h)

/-- The cubic `v^3 - v^2 - 2v + 1` has exactly one root in `(0.445, 0.446)`. -/
theorem rootV_unique : ∃! v : ℝ, RootV v := by
  have hcont : ContinuousOn (fun v : ℝ => v^3 - v^2 - 2*v + 1)
      (Set.Icc (445/1000) (446/1000)) := by fun_prop
  have hsub := intermediate_value_Icc' (by norm_num : (445/1000 : ℝ) ≤ 446/1000) hcont
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun v : ℝ => v^3 - v^2 - 2*v + 1) (446/1000))
      ((fun v : ℝ => v^3 - v^2 - 2*v + 1) (445/1000)) := by
    constructor <;> norm_num
  obtain ⟨v, ⟨hv1, hv2⟩, hfv⟩ := hsub h0
  simp only at hfv
  have hv1' : 445/1000 < v := by
    rcases lt_or_eq_of_le hv1 with h | h
    · exact h
    · subst h; norm_num at hfv
  have hv2' : v < 446/1000 := by
    rcases lt_or_eq_of_le hv2 with h | h
    · exact h
    · subst h; norm_num at hfv
  refine ⟨v, ⟨hv1', hv2', hfv⟩, ?_⟩
  rintro u ⟨hu1, hu2, hfu⟩
  have hfac : (u - v) * (u^2 + u*v + v^2 - u - v - 2) = 0 := by nlinarith
  rcases mul_eq_zero.1 hfac with h | h
  · linarith
  · nlinarith

/-- `(1-A)/(2-A) - v = (1-v)(v^2 - A)/(2-A)`, using `1 - 2v = v^2 (1 - v)`. -/
theorem four_gap (v A : ℝ) (hv : RootV v) (hA : A < 1) :
    (1-A)/(2-A) - v = (1-v)*(v^2 - A)/(2-A) := by
  obtain ⟨-, -, hf⟩ := hv
  have h2A : (2 - A) ≠ 0 := by intro h; linarith
  field_simp
  nlinarith

theorem four_ge (v A : ℝ) (hv : RootV v) (hA : A < 1) (hAv : A ≤ v^2) :
    1 + v ≤ 1 + (1-A)/(2-A) := by
  have h := four_gap v A hv hA
  have hv1 := hv.2.1
  have : 0 ≤ (1-v)*(v^2 - A)/(2-A) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

theorem four_gt (v A : ℝ) (hv : RootV v) (hA : A < 1) (hAv : A < v^2) :
    1 + v < 1 + (1-A)/(2-A) := by
  have h := four_gap v A hv hA
  have hv1 := hv.2.1
  have : 0 < (1-v)*(v^2 - A)/(2-A) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

/-- `U_6(A) > 1 + v` for `v^2 < A ≤ 9/40`: with `p(A) = (2-A)^2 (A - v) + 1 - A`,
`p(v^2) = -(1 - v^2) f(v) = 0` and `p(A) - p(v^2) = (A - v^2) Q` with `Q > 0`. -/
theorem six_gt (v A : ℝ) (hv : RootV v) (hAv : v^2 < A) (hA : A ≤ 9/40) :
    1 + v < 1 + A + (1-A)/(2-A)^2 := by
  obtain ⟨hv1, hv2, hf⟩ := hv
  have h2A : 0 < (2 - A)^2 := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = v^2 := ⟨_, rfl⟩
  rw [← hB] at hAv
  have hB1 : 19/100 < B := by rw [hB]; nlinarith
  have hB2 : B < 1/5 := by rw [hB]; nlinarith
  have hpB : (2-B)^2*(B - v) + 1 - B = 0 := by
    have : (2-B)^2*(B - v) + 1 - B = (v^3 - 2*v + 1) * (v^3 - v^2 - 2*v + 1) := by
      rw [hB]; ring
    rw [this, hf]; ring
  have hdiff : (2-A)^2*(A - v) + 1 - A - ((2-B)^2*(B - v) + 1 - B)
      = (A - B) * (A^2 + A*B + B^2 - (4+v)*(A+B) + 3 + 4*v) := by ring
  have hQ : 0 < A^2 + A*B + B^2 - (4+v)*(A+B) + 3 + 4*v := by nlinarith
  have hp : 0 < (2-A)^2*(A - v) + 1 - A := by
    have := mul_pos (by linarith : 0 < A - B) hQ
    linarith
  have : (1-A)/(2-A)^2 - (v - A) = ((2-A)^2*(A - v) + 1 - A)/(2-A)^2 := by
    rw [eq_div_iff h2A.ne', sub_mul, div_mul_cancel₀ _ h2A.ne']
    ring
  have : 0 < (1-A)/(2-A)^2 - (v - A) := by rw [this]; exact div_pos hp h2A
  linarith

/-- Every history rule is forced to ratio at least `1 + v`. -/
theorem forced_all (v A L : ℝ) (hv : RootV v) (hAL : Admissible A L) :
    ForcedLower (twoRate .history A L) (1 + v) := by
  have hv1 := hv.1
  have hv2 := hv.2.1
  rcases le_or_gt A (v^2) with h | h
  · exact forced_mono _ _ _ (Makespan3.four_job_lower .history A L hAL)
      (four_ge v A hv hAL.2.2 h)
  · rcases le_or_gt A (9/40) with h' | h'
    · have h19 : 19/100 ≤ A := by nlinarith
      exact forced_mono _ _ _ (Makespan3.six_job_lower A L hAL h19 h')
        (six_gt v A hv h h').le
    · exact forced_mono _ _ _ (Makespan3.three_job_lower A L hAL) (by linarith)

end Makespan3.HistoryOptimalProof

open Makespan3.HistoryOptimalProof in
theorem solution : Makespan3.HistoryOptimal := by
  refine ⟨rootV_unique, fun v hv => ?_⟩
  have hv1 := hv.1
  have hv2 := hv.2.1
  have hLlo : 194640/1000000 ≤ Lstar v := by
    unfold Lstar
    have : 0 ≤ (v - 445/1000) * (17 - 8*(v + 445/1000)) :=
      mul_nonneg (by linarith) (by linarith)
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hLhi : Lstar v ≤ v^2 := by
    unfold Lstar
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  refine ⟨⟨hLlo, hLhi⟩, fun A L hAL => forced_all v A L hv hAL, ?_, ?_⟩
  · intro A L hAL hS
    have hA : A = v^2 := by
      rcases lt_trichotomy A (v^2) with h | h | h
      · have := forced_le_strict _ _ _ (Makespan3.four_job_lower .history A L hAL) hS
        linarith [four_gt v A hv hAL.2.2 h]
      · exact h
      · rcases le_or_gt A (9/40) with h' | h'
        · have h19 : 19/100 ≤ A := by nlinarith
          have := forced_le_strict _ _ _ (Makespan3.six_job_lower A L hAL h19 h') hS
          linarith [six_gt v A hv h h']
        · have := forced_le_strict _ _ _ (Makespan3.three_job_lower A L hAL) hS
          linarith
    refine ⟨hA, ?_⟩
    by_contra hL
    push Not at hL
    subst hA
    obtain ⟨q, hq, hF⟩ := Makespan3.eight_job_lower v L hv hL hAL.2.1
    have := forced_le_strict _ _ _ hF hS
    linarith
  · intro L hL1 hL2
    have hAL : Admissible (v^2) L := ⟨by linarith, le_trans hL2 hLhi, by nlinarith⟩
    exact ⟨Makespan3.upper.1 v L hv hL1 hL2, forced_all v (v^2) L hv hAL⟩
