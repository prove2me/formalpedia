-- Prove2me | solution 1 for FrozenC72.exactDistance
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T18:10:35.285236+00:00
-- url     : https://prove2.me/submissions/471e5345-11a7-4b3b-9b80-fd5fe16d1464

import Definitions.hex_8e.hex_ba.Def_T69FrozenC72
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

namespace FrozenC72

/-- The rational point recorded by the frozen projection certificate. -/
def certificatePoint (i : Fin 19) : ℚ :=
  match i.val with
  | 0 => 6923 / 17300
  | 1 => 3627 / 69200
  | 2 => 37881 / 69200
  | 3 => 28279 / 69200
  | 4 => 28279 / 69200
  | 5 => 2107 / 34600
  | 6 => 2107 / 34600
  | 7 => 2107 / 34600
  | 8 => 0
  | 9 => 0
  | 10 => 1083 / 2768
  | 11 => 301 / 6920
  | 12 => 301 / 6920
  | 13 => 301 / 6920
  | 14 => 301 / 6920
  | 15 => 0
  | 16 => 1083 / 2768
  | 17 => 301 / 6920
  | _ => 0

/-- Exact arithmetic check of the complete 19-coordinate distance certificate.
This is the distance of the certified point, not by itself a proof that the
point is attainable or optimal. -/
theorem certificatePoint_distance :
    (∑ i : Fin 19, (certificatePoint i - frozenTarget i) ^ 2) =
      (4944133 : ℚ) / 69200000 := by
  norm_num [Fin.sum_univ_succ, certificatePoint, frozenTarget, baseTarget,
    centerTarget]

private def stage5Edges : Finset Edge := {(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)}
private def stage6Edges : Finset Edge :=
  {(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)}

private theorem genuine_stage5 (q : History) (h : Genuine q) : q 1 ∈ stage5Edges := by
  rcases h with ⟨h0, h1, _⟩
  simp [triangle] at h0
  rcases h0 with h0 | h0 | h0 <;>
    norm_num [afterStage4, insertVertex, triangle, undirectedEdge, h0, stage5Edges] at h1 ⊢ <;>
    tauto

private theorem genuine_stage6 (q : History) (h : Genuine q) : q 2 ∈ stage6Edges := by
  have h5 := genuine_stage5 q h
  rcases h with ⟨h0, _, h2⟩
  simp [triangle] at h0
  simp [stage5Edges] at h5
  rcases h0 with h0 | h0 | h0 <;>
    rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 <;>
    norm_num [afterStage5, afterStage4, insertVertex, triangle, undirectedEdge,
      h0, h5, stage6Edges] at h2 ⊢ <;>
    tauto

private def ind (e f : Edge) : ℝ := if e = f then 1 else 0

private def score (q : History) : ℝ :=
  149133 +
  (-101890) * ind (q 0) (0,1) + 50945 * ind (q 0) (0,2) + 50945 * ind (q 0) (1,2) +
  (-91355) * ind (q 1) (0,1) + (-91355) * ind (q 1) (0,2) +
  61480 * ind (q 1) (0,3) + 61480 * ind (q 1) (1,2) +
  61480 * ind (q 1) (1,3) + (-1730) * ind (q 1) (2,3) +
  (-1038) * ind (q 2) (0,1) + (-108723) * ind (q 2) (0,2) +
  44112 * ind (q 2) (0,3) + 44112 * ind (q 2) (0,4) +
  44112 * ind (q 2) (1,2) + 44112 * ind (q 2) (1,3) +
  (-1038) * ind (q 2) (1,4) + (-108723) * ind (q 2) (2,3) +
  44112 * ind (q 2) (2,4) + (-1038) * ind (q 2) (3,4)

private theorem score_identity (q : History) :
    (∑ i : Fin 19, ((certificatePoint i : ℝ) - (frozenTarget i : ℝ)) *
      (vertexVector q i - (certificatePoint i : ℝ))) = score q / 1038000 := by
  norm_num [Fin.sum_univ_succ, certificatePoint, frozenTarget, baseTarget,
    centerTarget, vertexVector, coordinate, score, ind]
  ring_nf
  simp only [ite_mul, one_mul, zero_mul]
  norm_num

private theorem score_nonnegative (q : History) (hg : Genuine q) : 0 ≤ score q := by
  have h0 := hg.1
  have h1 := hg.2.1
  have h5 := genuine_stage5 q hg
  have h6 := genuine_stage6 q hg
  have h2 := hg.2.2
  simp [triangle] at h0
  simp [stage5Edges] at h5
  simp [stage6Edges] at h6
  rcases h0 with h0 | h0 | h0 <;>
    rcases h5 with h5 | h5 | h5 | h5 | h5 | h5
  all_goals
    norm_num [afterStage4, insertVertex, triangle, undirectedEdge, h0, h5, Fin.ext_iff] at h1
  all_goals
    rcases h6 with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
  all_goals
    norm_num [afterStage5, afterStage4, insertVertex, triangle, undirectedEdge,
      h0, h5, h6, Fin.ext_iff] at h2
  all_goals
    norm_num [score, ind, h0, h5, h6, Fin.ext_iff]

private theorem vertex_supporting_inequality (q : History) (hg : Genuine q) :
    0 ≤ ∑ i : Fin 19, ((certificatePoint i : ℝ) - (frozenTarget i : ℝ)) *
      (vertexVector q i - (certificatePoint i : ℝ)) := by
  rw [score_identity]
  exact div_nonneg (score_nonnegative q hg) (by norm_num)

private def projectionHistory : Fin 12 → History := ![
  ![(0,1), (0,2), (0,3)], ![(0,1), (0,2), (0,4)],
  ![(0,1), (0,2), (1,2)], ![(0,1), (0,2), (1,3)],
  ![(0,1), (0,2), (2,4)], ![(0,1), (0,3), (0,2)],
  ![(0,1), (1,2), (0,2)], ![(0,1), (1,3), (0,2)],
  ![(0,2), (0,1), (2,3)], ![(1,2), (0,1), (0,2)],
  ![(1,2), (0,1), (2,3)], ![(1,2), (0,2), (2,3)]]

private noncomputable def projectionWeight : Fin 12 → ℝ := ![
  301/6920, 301/6920, 301/6920, 301/6920, 301/6920,
  2107/34600, 2107/34600, 2107/34600, 3627/69200,
  14433/69200, 10219/69200, 13229/69200]

private noncomputable def projectionLaw (q : History) : ℝ :=
  ∑ i : Fin 12, if q = projectionHistory i then projectionWeight i else 0

private theorem projectionHistory_genuine (i : Fin 12) : Genuine (projectionHistory i) := by
  fin_cases i <;> (unfold Genuine; decide)

private theorem projectionWeight_pos (i : Fin 12) : 0 < projectionWeight i := by
  fin_cases i <;> norm_num [projectionWeight]

private theorem projection_sum (f : History → ℝ) :
    (∑ q : History, projectionLaw q * f q) =
      ∑ i : Fin 12, projectionWeight i * f (projectionHistory i) := by
  classical
  simp_rw [projectionLaw, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul]
  simp

private theorem projection_isLaw : IsLaw projectionLaw := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro q _
    unfold projectionLaw
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> simp [le_of_lt (projectionWeight_pos i)]
  · intro q hq
    unfold projectionLaw
    apply Finset.sum_eq_zero
    intro i _
    have hn : q ≠ projectionHistory i := by
      intro h
      subst q
      exact hq (projectionHistory_genuine i)
    simp [hn]
  · have hs := projection_sum (fun _ => 1)
    simp only [mul_one] at hs
    rw [hs]
    norm_num [projectionWeight, Fin.sum_univ_succ]

private theorem projection_barycenter (i : Fin 19) :
    barycenter projectionLaw i = (certificatePoint i : ℝ) := by
  unfold barycenter
  rw [projection_sum]
  have h2 : (2 : Fin 3) = Fin.succ (Fin.succ (0 : Fin 1)) := by decide
  fin_cases i <;>
    norm_num [vertexVector, coordinate, projectionWeight, projectionHistory,
      certificatePoint, Fin.sum_univ_succ, Fin.ext_iff] <;>
    simp only [h2, Matrix.cons_val_succ, Matrix.cons_val_zero] <;>
    norm_num [Fin.ext_iff]

private theorem projection_distance_real :
    (∑ i : Fin 19, ((certificatePoint i : ℝ) - (frozenTarget i : ℝ)) ^ 2) =
      (4944133 : ℝ) / 69200000 := by
  norm_num [Fin.sum_univ_succ, certificatePoint, frozenTarget, baseTarget,
    centerTarget]
/-- Any feasible law is pointwise nonnegative, including off the legal domain. -/
private theorem law_nonnegative (μ : History → ℝ) (hμ : IsLaw μ) (q : History) : 0 ≤ μ q := by
  classical
  by_cases hg : Genuine q
  · exact hμ.1 q hg
  · rw [hμ.2.1 q hg]

/-- A supporting inequality on all genuine vertices extends to every law. -/
private theorem mixed_supporting_inequality (point : Fin 19 → ℝ)
    (hvertex : ∀ q : History, Genuine q →
      0 ≤ ∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) *
        (vertexVector q i - point i))
    (μ : History → ℝ) (hμ : IsLaw μ) :
    0 ≤ ∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) *
      (barycenter μ i - point i) := by
  classical
  have hnon : ∀ q : History,
      0 ≤ μ q * (∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) *
        (vertexVector q i - point i)) := by
    intro q
    by_cases hg : Genuine q
    · exact mul_nonneg (law_nonnegative μ hμ q) (hvertex q hg)
    · rw [hμ.2.1 q hg, zero_mul]
  have hsum : 0 ≤ ∑ q : History,
      μ q * (∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) *
        (vertexVector q i - point i)) := by
    exact Finset.sum_nonneg (fun q _ => hnon q)
  have heq : (∑ q : History,
      μ q * (∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) *
        (vertexVector q i - point i))) =
      ∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) *
        (barycenter μ i - point i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ q : History, μ q * ((point i - (frozenTarget i : ℝ)) *
          (vertexVector q i - point i))) =
          ∑ q : History, ((point i - (frozenTarget i : ℝ)) *
            (μ q * vertexVector q i) - μ q * ((point i - (frozenTarget i : ℝ)) * point i)) := by
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = (point i - (frozenTarget i : ℝ)) * (barycenter μ i - point i) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          hμ.2.2, one_mul, barycenter]
        ring
  rw [heq] at hsum
  exact hsum

/-- The projection lower bound follows from the supporting inequality and
nonnegativity of the squared displacement. -/
private theorem lower_of_support (point : Fin 19 → ℝ) (d : ℝ)
    (hd : (∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) ^ 2) = d)
    (hvertex : ∀ q : History, Genuine q →
      0 ≤ ∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) *
        (vertexVector q i - point i))
    (μ : History → ℝ) (hμ : IsLaw μ) : d ≤ squaredDistance μ := by
  have hdual := mixed_supporting_inequality point hvertex μ hμ
  have hsq : 0 ≤ ∑ i : Fin 19, (barycenter μ i - point i) ^ 2 := by
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hid : squaredDistance μ =
      (∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) ^ 2) +
      2 * (∑ i : Fin 19, (point i - (frozenTarget i : ℝ)) *
        (barycenter μ i - point i)) +
      ∑ i : Fin 19, (barycenter μ i - point i) ^ 2 := by
    unfold squaredDistance
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  nlinarith

theorem exactDistance : ExactDistanceClaim := by
  constructor
  · refine ⟨projectionLaw, projection_isLaw, ?_⟩
    unfold squaredDistance
    simp_rw [projection_barycenter]
    exact projection_distance_real
  · intro μ hμ
    exact lower_of_support (fun i => (certificatePoint i : ℝ))
      ((4944133 : ℝ) / 69200000) projection_distance_real
      vertex_supporting_inequality μ hμ


end FrozenC72

theorem solution : FrozenC72.ExactDistanceClaim := FrozenC72.exactDistance

#print axioms solution
