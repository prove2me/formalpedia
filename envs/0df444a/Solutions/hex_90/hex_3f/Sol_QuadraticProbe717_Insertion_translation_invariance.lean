-- Prove2me | solution 1 for QuadraticProbe717.Insertion.translation_invariance
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:50:40.69354+00:00
-- url     : https://prove2.me/submissions/99de2564-858a-4d04-88ab-e4f37a89ca2b

import Definitions.hex_3f.hex_ec.Def_QuadraticProbe717_Insertion_laws


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace QuadraticProbe717.Insertion

lemma qp_find_map {n : ℕ} (A : Finset (ZMod n)) (d : ZMod n) (l : List (ZMod n)) :
    (l.map (· + d)).find? (fun x => decide (x ∉ A.map (Equiv.addRight d).toEmbedding)) =
      (l.find? (fun x => decide (x ∉ A))).map (· + d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ∈ A
    · simp [ha]
    · simp [ha]

lemma qp_insertAlong_map {n : ℕ} (A : Finset (ZMod n)) (d : ZMod n) (l : List (ZMod n)) :
    insertAlong (A.map (Equiv.addRight d).toEmbedding) (l.map (· + d)) =
      (insertAlong A l).map (Equiv.addRight d).toEmbedding := by
  unfold insertAlong
  rw [qp_find_map]
  cases h : l.find? (fun x => decide (x ∉ A)) with
  | none => simp
  | some x => simp [Finset.map_insert]

lemma qp_probeList_add (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (h d : ZMod n) :
    probeList n π (h + d) = (probeList n π h).map (· + d) := by
  unfold probeList
  rw [List.map_map]
  congr 1
  funext x
  simp only [Function.comp]
  ring

lemma qp_occupied_map (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (d : ZMod n) :
    ∀ (hs : List (ZMod n)) (A : Finset (ZMod n)),
      hs.foldl (fun A h => insertAlong A (probeList n π (h + d)))
          (A.map (Equiv.addRight d).toEmbedding) =
        (hs.foldl (fun A h => insertAlong A (probeList n π h)) A).map
          (Equiv.addRight d).toEmbedding := by
  intro hs
  induction hs with
  | nil => intro A; simp
  | cons h hs ih =>
    intro A
    simp only [List.foldl_cons]
    rw [qp_probeList_add, qp_insertAlong_map, ih]

lemma qp_occupied_shift (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (d : ZMod n)
    (hs : List (ZMod n)) :
    occupied n π (hs.map (· + d)) = (occupied n π hs).map (Equiv.addRight d).toEmbedding := by
  unfold occupied
  rw [List.foldl_map]
  have := qp_occupied_map n π d hs ∅
  simpa using this

lemma qp_occupiedPMF_shift (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (d : ZMod n) :
    (occupiedPMF n m π).map (fun A => A.map (Equiv.addRight d).toEmbedding) =
      occupiedPMF n m π := by
  unfold occupiedPMF
  rw [PMF.map_comp]
  have hfun : ((fun A : Finset (ZMod n) => A.map (Equiv.addRight d).toEmbedding) ∘
      (fun h : Fin m → ZMod n => occupied n π (List.ofFn h))) =
      (fun h : Fin m → ZMod n => occupied n π (List.ofFn h)) ∘ (fun h => fun i => h i + d) := by
    funext h
    simp only [Function.comp]
    rw [← qp_occupied_shift, List.map_ofFn]
    rfl
  rw [hfun, ← PMF.map_comp]
  congr 1
  unfold uniformHashes
  ext x
  rw [PMF.map_apply, PMF.uniformOfFintype_apply]
  rw [tsum_eq_single (fun i => x i - d)]
  · simp [PMF.uniformOfFintype_apply]
  · intro b hb
    have : x ≠ fun i => b i + d := by
      intro hx
      apply hb
      funext i
      simp [hx]
    simp [this]

theorem qp_state_shift (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (rate : ℝ≥0) (d : ZMod n) :
    Measure.map (fun A : Finset (ZMod n) => A.map (Equiv.addRight d).toEmbedding)
      (poissonState n π rate) = poissonState n π rate := by
  have hm : Measurable (fun A : Finset (ZMod n) => A.map (Equiv.addRight d).toEmbedding) :=
    measurable_from_top
  unfold poissonState
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext r
  rw [Measure.map_smul, PMF.toMeasure_map (p := occupiedPMF n r π) (hf := hm), qp_occupiedPMF_shift]

end QuadraticProbe717.Insertion

open QuadraticProbe717.Insertion in
theorem solution (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (rate : ℝ≥0) (c : ZMod n) :
    MeasureTheory.Measure.map (fun A => fun i : ZMod n => vacancy n (i + c) A)
        (poissonState n π rate) =
      MeasureTheory.Measure.map (fun A => fun i : ZMod n => vacancy n i A)
        (poissonState n π rate) := by
  have hV : Measurable (fun (A : Finset (ZMod n)) (i : ZMod n) => vacancy n i A) :=
    measurable_from_top
  have hS : Measurable (fun A : Finset (ZMod n) => A.map (Equiv.addRight (-c)).toEmbedding) :=
    measurable_from_top
  have hfun : (fun A => fun i : ZMod n => vacancy n (i + c) A) =
      (fun (A : Finset (ZMod n)) (i : ZMod n) => vacancy n i A) ∘
        (fun A : Finset (ZMod n) => A.map (Equiv.addRight (-c)).toEmbedding) := by
    funext A i
    simp only [Function.comp, vacancy]
    congr 1
    apply propext
    simp
  rw [hfun, ← MeasureTheory.Measure.map_map hV hS, qp_state_shift]
