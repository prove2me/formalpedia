-- Prove2me | solution 1 for CyclicForrelation.Even.sample_postprocess_eq
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T10:06:22.78153+00:00
-- url     : https://prove2.me/submissions/c5427b09-b83a-48fb-abed-1f1a43b39371

import Mathlib
import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling

namespace SamplePostprocessAux

/-- Indexing into a flattened list whose blocks all have length `q`. -/
theorem getElem?_flatMap_uniform {α β : Type*} (g : α → List β) (q : ℕ) :
    ∀ (L : List α), (∀ a ∈ L, (g a).length = q) →
      ∀ (j i : ℕ) (hj : j < L.length), i < q →
        (L.flatMap g)[j * q + i]? = (g L[j])[i]? := by
  intro L
  induction L with
  | nil => intro _ j i hj; simp at hj
  | cons a L ih =>
      intro hg j i hj hi
      have ha : (g a).length = q := hg a (by simp)
      rw [List.flatMap_cons]
      rcases j with _ | j
      · rw [zero_mul, zero_add, List.getElem?_append_left (by omega)]
        simp
      · rw [List.getElem?_append_right (by rw [ha]; nlinarith),
          show (j + 1) * q + i - (g a).length = j * q + i by rw [ha]; ring_nf; omega]
        simp only [List.getElem_cons_succ]
        exact ih (fun b hb => hg b (by simp [hb])) j i (by simpa using hj) hi

end SamplePostprocessAux

open SamplePostprocessAux CyclicForrelation.Even in
theorem solution (n k q : ℕ) (f : (Fin k × Cube n) → Bool) (X : SampleArray n k q) :
    samplePostprocess X ((sampleQueries X).map f) =
      cartesianEstimator (fun j x => f (j, x)) X := by
  have key : ∀ (j : Fin k) (i : Fin q),
      ((sampleQueries X).map f).getD (j.val * q + i.val) false = f (j, X j i) := by
    intro j i
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, sampleQueries,
      getElem?_flatMap_uniform _ q (List.finRange k) (fun a _ => by simp) j.val i.val
        (by simp) i.isLt]
    simp
  unfold samplePostprocess cartesianEstimator cycleKernel
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [key]
