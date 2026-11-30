-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.normalization_synchronizes_witness_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:23:49.365822+00:00
-- url     : https://prove2.me/submissions/11b42608-ca81-4870-856c-1851311fd311

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Theorems.hex_cd.hex_cd.Thm_StudentTeacher976_Adaptivity_normalization_valid_coordinate_iff_pool_has_witness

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
namespace StudentTeacher976.Adaptivity.NormalizationCoverageViaPool
open NormalizationSemantic
theorem coverage {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ Y∈f X t H,Y.length=X.length)
    (j : ℕ) (hj : j<X.length) (Y : List Word) (hY : Y∈normalize W f X t H) :
    ValidWitness W (X.getD j []) (Y.getD j []) ↔
      ∃ V∈normalize W f X t H,ValidWitness W (X.getD j []) (V.getD j []) := by
  constructor
  · intro hv
    exact ⟨Y,hY,hv⟩
  · rintro ⟨V,hV,hv⟩
    have hlen : ∀ U∈normalize W f X t H,U.length=X.length := by
      intro U hU
      rw [NormalizationSemantic.normalize_eq] at hU
      obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hU
      exact (row_length W f X t H Z).trans (hshape Z hZ)
    have hjY : j<Y.length := by rw [hlen Y hY];exact hj
    have hjV : j<V.length := by rw [hlen V hV];exact hj
    exact (normalization_valid_coordinate_iff_pool_has_witness W f X t H Y hY j hjY).mpr
      ((normalization_valid_coordinate_iff_pool_has_witness W f X t H V hV j hjV).mp hv)
end StudentTeacher976.Adaptivity.NormalizationCoverageViaPool
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ Y∈f X t H,Y.length=X.length)
    (j : ℕ) (hj : j<X.length) (Y : List Word) (hY : Y∈normalize W f X t H) :
    ValidWitness W (X.getD j []) (Y.getD j []) ↔
      ∃ V∈normalize W f X t H,ValidWitness W (X.getD j []) (V.getD j [])  := NormalizationCoverageViaPool.coverage W f X t H hshape j hj Y hY
end
