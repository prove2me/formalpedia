-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.tuple_normalization_with_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:20:05.587098+00:00
-- url     : https://prove2.me/submissions/1af1e32c-7bc4-43b5-9837-b37084a40fc1

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_1b.hex_c2.Thm_StudentTeacher976_Adaptivity_normalization_preserves_supplied_advice
import Theorems.hex_80.hex_20.Thm_StudentTeacher976_Adaptivity_normalization_coordinate_values_have_origins

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceNormalizationViaSameAdvice
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem uniform (i : ℕ) (L : Language) (W : WitnessPresentation i L) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧ ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
      F (tup [tup X,List.replicate (t+1) true,tup (H.map fun B => tup (B.map encodeReply))]) =
        tup ((f X t H).map tup)) :
    ∃ F : Word → Word, InFPAdvice i F ∧ ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
      F (tup [tup X,List.replicate (t+1) true,tup (H.map fun B => tup (B.map encodeReply))]) =
        tup ((normalize W f X t H).map tup) := by
  obtain ⟨F,⟨R,b,a,hR,hb,hRs⟩,hFs⟩ := hf
  obtain ⟨N,hN,hNs⟩ := normalization_preserves_supplied_advice i L W f a
    ⟨R,hR,by intro X t H; exact (hRs _).trans (hFs X t H)⟩
  refine ⟨fun s => N (tup [s,a s.length]),⟨N,b,a,hN,hb,fun _ => rfl⟩,?_⟩
  intro X t H
  exact hNs X t H
end StudentTeacher976.Adaptivity.AdviceNormalizationViaSameAdvice
end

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
 theorem test_mono {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) (hY : Y ∈ f X t H) (z : TupleReply)
     (h : TupleTest W X Y z) : TupleTest W X (row W f X t H Y) z := by
   have hlen := h.1
   refine ⟨(row_length W f X t H Y).trans h.1,?_,?_⟩
   · intro j hj
     rw [row_getD W f X t H Y j (by omega)]
     rcases selected_cases W (X.getD j []) (pool f X t H j) (Y.getD j []) with he | hv
     · rw [he]
       exact h.2.1 j hj
     · exact hv.1
   · intro hj hz
     rw [row_getD W f X t H Y z.1 (by omega)]
     apply selected_valid
     refine ⟨Y.getD z.1 [],?_,h.2.2 hj hz⟩
     exact List.mem_append_right _ (List.mem_map.mpr ⟨Y,hY,rfl⟩)

 theorem wins_normalize {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (n k q : ℕ) (hshape : TupleStudentShape W n k q f) (hwin : TupleStudentWins W n k q f) :
     TupleStudentWins W n k q (normalize W f) := by
   intro X H hX hH
   obtain ⟨t,ht,j,hj,hraw⟩ := hwin X H hX hH
   have hHp : TupleHistoryShape W n k q t (H.take t) := by
     refine ⟨by simp [List.length_take,hH.1,Nat.min_eq_left (Nat.le_of_lt ht)],?_⟩
     exact fun B hB => hH.2 B (List.mem_of_mem_take hB)
   have hlen : (f X t (H.take t)).length = q := (hshape.1 X t (H.take t) hX ht hHp).1
   have hjf : j < (f X t (H.take t)).length := by omega
   have hmem : (f X t (H.take t)).getD j [] ∈ f X t (H.take t) := by
     rw [List.getD_eq_getElem _ _ hjf]
     exact List.getElem_mem _
   refine ⟨t,ht,j,hj,?_⟩
   have he : (normalize W f X t (H.take t)).getD j [] = row W f X t (H.take t) ((f X t (H.take t)).getD j []) := by
     rw [normalize_eq,List.getD_eq_getElem _ _ (by simpa using hjf),List.getElem_map,List.getD_eq_getElem _ _ hjf]
   rw [he]
   exact test_mono W f X t (H.take t) _ hmem _ hraw


end StudentTeacher976.Adaptivity.NormalizationSemantic
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizationShapeViaSupport
open NormalizationSemantic
theorem shape {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
    (n k q : ℕ) (hshape : TupleStudentShape W n k q f) :
    TupleStudentShape W n k q (normalize W f) := by
  constructor
  · intro X t H hX ht hH
    obtain ⟨hcount,hrows⟩ := hshape.1 X t H hX ht hH
    constructor
    · simpa only [NormalizationSemantic.normalize_eq,List.length_map] using hcount
    · intro Z hZ
      have hZorig := hZ
      rw [NormalizationSemantic.normalize_eq] at hZ
      obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hZ
      have hlen : (row W f X t H Y).length=k := (row_length W f X t H Y).trans (hrows Y hY).1
      refine ⟨hlen,?_⟩
      intro a ha
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ha
      have hjk : j<k := by simpa only [hlen] using hj
      have hpool : ∀ v∈pool f X t H j,v.length=W.length.eval n := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
          obtain ⟨B,hB,hzB⟩ := List.mem_flatten.mp hz
          have hzs := ((hH.2 B hB).2 z hzB).2
          have hjz : j<z.2.length := by rw [hzs.1];exact hjk
          apply hzs.2
          rw [List.getD_eq_getElem _ [] hjz]
          exact List.getElem_mem _
        · obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hv
          have hVs := hrows V hV
          have hjV : j<V.length := by rw [hVs.1];exact hjk
          apply hVs.2
          rw [List.getD_eq_getElem _ [] hjV]
          exact List.getElem_mem _
      have hm := normalization_coordinate_values_have_origins W f X t H _ hZorig j
      have hw := hpool _ hm
      simpa only [List.getD_eq_getElem _ [] hj,he] using hw
  · intro X t H hX ht
    rw [NormalizationSemantic.normalize_eq,hshape.2 X t H hX ht,List.map_nil]
end StudentTeacher976.Adaptivity.NormalizationShapeViaSupport
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) :
    (∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((normalize W f X t H).map tup)) ∧
    ∀ n k q : ℕ, TupleStudentShape W n k q f →
      TupleStudentShape W n k q (normalize W f) ∧
      (TupleStudentWins W n k q f → TupleStudentWins W n k q (normalize W f)) := by
  refine ⟨AdviceNormalizationViaSameAdvice.uniform i L W f hf, ?_⟩
  intro n k q hs
  exact ⟨NormalizationShapeViaSupport.shape W f n k q hs,
    NormalizationSemantic.wins_normalize W f n k q hs⟩
end
