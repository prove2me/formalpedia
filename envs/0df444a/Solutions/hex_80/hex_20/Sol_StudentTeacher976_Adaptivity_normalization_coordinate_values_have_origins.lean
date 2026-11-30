-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.normalization_coordinate_values_have_origins
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:20:02.544483+00:00
-- url     : https://prove2.me/submissions/326b71e0-b3a2-49d2-b231-2909815f97c2

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizationSemantic

 def pool (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply)) (j : ℕ) : List Word :=
   (H.flatten.map fun z => z.2.getD j []) ++ ((f X t H).map fun Z => Z.getD j [])
 noncomputable def selected {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (pool : List Word) (fallback : Word) : Word := by
   classical
   exact (pool.find? fun w => decide (ValidWitness W a w)).getD fallback
 noncomputable def row {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) : List Word :=
   Y.mapIdx fun j y => selected W (X.getD j []) (pool f X t H j) y
 theorem normalize_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) :
     normalize W f X t H = (f X t H).map (row W f X t H) := rfl
 theorem selected_cases {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (l : List Word) (fallback : Word) :
     selected W a l fallback = fallback ∨ ValidWitness W a (selected W a l fallback) := by
   classical
   unfold selected
   cases hh : l.find? (fun w => decide (ValidWitness W a w)) with
   | none => exact Or.inl rfl
   | some w =>
     right
     simpa only [Option.getD_some] using (show ValidWitness W a w by simpa using List.find?_some hh)
 theorem selected_valid {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (l : List Word) (fallback : Word)
     (h : ∃ w ∈ l, ValidWitness W a w) : ValidWitness W a (selected W a l fallback) := by
   classical
   have hs : (l.find? (fun w => decide (ValidWitness W a w))).isSome := by simpa [List.find?_isSome] using h
   obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hs
   unfold selected
   rw [hw]
   simpa using List.find?_some hw
 theorem row_length {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) :
     (row W f X t H Y).length = Y.length := by simp [row]
 theorem row_getD {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) (j : ℕ) (hj : j < Y.length) :
     (row W f X t H Y).getD j [] = selected W (X.getD j []) (pool f X t H j) (Y.getD j []) := by
   rw [List.getD_eq_getElem _ _ (by simpa only [row_length] using hj),List.getD_eq_getElem Y [] hj]
   simp [row]

end StudentTeacher976.Adaptivity.NormalizationSemantic
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizationCoordinateSupport
open NormalizationSemantic
private theorem out_of_range (Y : List Word) (j : ℕ) (hj : ¬ j<Y.length) : Y.getD j []=[] := by
  rw [List.getD_eq_getElem?_getD,List.getD_getElem?]
  simp only [dif_neg hj]
theorem support {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (Z : List Word) (hZ : Z∈normalize W f X t H) (j : ℕ) :
    Z.getD j []∈(H.flatten.map fun z => z.2.getD j []) ++ ((f X t H).map fun Y => Y.getD j []) := by
  classical
  rw [NormalizationSemantic.normalize_eq] at hZ
  obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hZ
  have hraw : Y.getD j []∈pool f X t H j :=
    List.mem_append_right _ (List.mem_map.mpr ⟨Y,hY,rfl⟩)
  change (row W f X t H Y).getD j []∈pool f X t H j
  by_cases hj : j<Y.length
  · rw [row_getD W f X t H Y j hj]
    unfold selected
    cases hf : (pool f X t H j).find? (fun w => decide (ValidWitness W (X.getD j []) w)) with
    | none => exact hraw
    | some w => exact List.mem_of_find?_eq_some hf
  · have hz : (row W f X t H Y).getD j []=[] :=
      out_of_range _ j (by simpa only [row_length] using hj)
    rw [hz]
    simpa only [out_of_range Y j hj] using hraw
end StudentTeacher976.Adaptivity.NormalizationCoordinateSupport
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (Z : List Word) (hZ : Z∈normalize W f X t H) (j : ℕ) :
    Z.getD j []∈(H.flatten.map fun z => z.2.getD j []) ++ ((f X t H).map fun Y => Y.getD j []) := NormalizationCoordinateSupport.support W f X t H Z hZ j
end
