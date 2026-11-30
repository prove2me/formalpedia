-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.tuple_student_normalization_idempotent_all_batches
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:15:42.426491+00:00
-- url     : https://prove2.me/submissions/81f30025-bd63-4f3c-ba61-b1135e1e3e6f

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Theorems.hex_56.hex_3e.Thm_StudentTeacher976_Adaptivity_tuple_student_normalization_fixed_point_iff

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

 theorem shape_normalize {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (n k q : ℕ) (hshape : TupleStudentShape W n k q f) : TupleStudentShape W n k q (normalize W f) := by
   constructor
   · intro X t H hX ht hH
     obtain ⟨hlen,hYs⟩ := hshape.1 X t H hX ht hH
     constructor
     · simpa only [normalize_eq,List.length_map] using hlen
     · intro Y' hY'
       rw [normalize_eq] at hY'
       obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hY'
       have hys := hYs Y hY
       have hYlen := hys.1
       have hXlen := hX.1
       have hraw : TupleTest W X Y (X.length,[]) := by
         refine ⟨hys.1.trans hX.1.symm,?_,?_⟩
         · intro j hj
           have hjY : j < Y.length := by omega
           have hya : Y.getD j [] ∈ Y := by rw [List.getD_eq_getElem _ _ hjY]; exact List.getElem_mem _
           have hxa : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
           rw [hys.2 _ hya,hX.2 _ hxa]
         · intro h; omega
       have htest := test_mono W f X t H Y hY _ hraw
       refine ⟨(row_length W f X t H Y).trans hys.1,?_⟩
       intro a ha
       obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ha
       have hjX : j < X.length := by rw [row_length,hys.1] at hj; omega
       have hxa : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hjX]; exact List.getElem_mem _
       have hja := htest.2.1 j hjX
       rw [List.getD_eq_getElem _ _ hj,he,hX.2 _ hxa] at hja
       exact hja
   · intro X t H hX ht
     rw [normalize_eq,hshape.2 X t H hX ht,List.map_nil]

end StudentTeacher976.Adaptivity.NormalizationSemantic
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.UnshapedNormalizationIdempotence
open NormalizationSemantic
private theorem out_of_range (Y : List Word) (j : ℕ) (hj : ¬ j<Y.length) : Y.getD j []=[] := by
  rw [List.getD_eq_getElem?_getD,List.getD_getElem?]
  simp only [dif_neg hj]
private theorem find_only {α : Type} (p : α → Bool) (B : List α) (w : α)
    (hm : w∈B) (hp : p w=true) (hunique : ∀ v∈B,p v=true → v=w) : B.find? p=some w := by
  have hs : (B.find? p).isSome := List.find?_isSome.mpr ⟨w,hm,hp⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
  have he := hunique v (List.mem_of_find?_eq_some hv) (List.find?_some hv)
  simpa only [he] using hv
private theorem valid_empty_unique {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (a w : Word) (hw : ValidWitness W a w) (he : ValidWitness W a []) : w=[] := by
  apply List.length_eq_zero_iff.mp
  have h1 := hw.1
  have h0 := he.1
  simp only [List.length_nil] at h0
  omega

theorem pool_first {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply)) (j : ℕ) :
    ((pool (normalize W f) X t H j).find?
      (fun w => @decide (ValidWitness W (X.getD j []) w) (Classical.propDecidable _)))=
    ((pool f X t H j).find?
      (fun w => @decide (ValidWitness W (X.getD j []) w) (Classical.propDecidable _))) := by
  classical
  let A := H.flatten.map fun z => z.2.getD j []
  let B := (f X t H).map fun Y => Y.getD j []
  let p := fun w => decide (ValidWitness W (X.getD j []) w)
  let Bnew := (normalize W f X t H).map fun Y => Y.getD j []
  change (A++Bnew).find? p=(A++B).find? p
  cases hA : A.find? p with
  | some w => simp [List.find?_append,hA]
  | none =>
    cases hB : B.find? p with
    | none =>
      have hwhole : (pool f X t H j).find? p=none := by
        change (A++B).find? p=none
        simp [List.find?_append,hA,hB]
      have hnew : Bnew=B := by
        change (normalize W f X t H).map (fun Y => Y.getD j [])=B
        rw [NormalizationSemantic.normalize_eq]
        simp only [List.map_map,B,Function.comp_def]
        apply List.map_congr_left
        intro Y hY
        by_cases hj : j<Y.length
        · rw [row_getD W f X t H Y j hj]
          unfold selected
          change ((pool f X t H j).find? p).getD (Y.getD j [])=_
          rw [hwhole]
          rfl
        · rw [out_of_range _ j (by simpa only [row_length] using hj),out_of_range Y j hj]
      rw [hnew]
    | some w =>
      have hwhole : (pool f X t H j).find? p=some w := by
        change (A++B).find? p=some w
        simp [List.find?_append,hA,hB]
      have hp : p w=true := List.find?_some hB
      have hw : ValidWitness W (X.getD j []) w := of_decide_eq_true hp
      have hnewvalid : ∀ Z∈normalize W f X t H,
          ValidWitness W (X.getD j []) (Z.getD j []) → Z.getD j []=w := by
        intro Z hZ hv
        rw [NormalizationSemantic.normalize_eq] at hZ
        obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hZ
        by_cases hj : j<Y.length
        · rw [row_getD W f X t H Y j hj]
          unfold selected
          change ((pool f X t H j).find? p).getD (Y.getD j [])=_
          rw [hwhole]
          rfl
        · have hz : (row W f X t H Y).getD j []=[] :=
            out_of_range _ j (by simpa only [row_length] using hj)
          have he : w=[] := valid_empty_unique W _ w hw (by simpa only [hz] using hv)
          rw [hz,he]
      have hnewmem : w∈Bnew := by
        have hm := List.mem_of_find?_eq_some hB
        obtain ⟨Y,hY,hy⟩ := List.mem_map.mp hm
        apply List.mem_map.mpr
        refine ⟨row W f X t H Y,?_,?_⟩
        · rw [NormalizationSemantic.normalize_eq]
          exact List.mem_map.mpr ⟨Y,hY,rfl⟩
        · by_cases hj : j<Y.length
          · rw [row_getD W f X t H Y j hj]
            unfold selected
            change ((pool f X t H j).find? p).getD (Y.getD j [])=_
            rw [hwhole]
            rfl
          · have hz : (row W f X t H Y).getD j []=[] :=
              out_of_range _ j (by simpa only [row_length] using hj)
            rw [hz]
            exact (out_of_range Y j hj).symm.trans hy
      have hnewfind : Bnew.find? p=some w := find_only p Bnew w hnewmem hp (by
        intro v hv hpv
        obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hv
        exact hnewvalid Z hZ (of_decide_eq_true hpv))
      simp [List.find?_append,hA,hB,hnewfind]


end StudentTeacher976.Adaptivity.UnshapedNormalizationIdempotence
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizationProjectionViaFixedPoint
open NormalizationSemantic
theorem idempotent {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply)) :
    normalize W (normalize W f) X t H=normalize W f X t H := by
  classical
  apply (tuple_student_normalization_fixed_point_iff W (normalize W f) X t H).mpr
  intro Y hY j hj w hfind
  rw [NormalizationSemantic.normalize_eq] at hY
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hY
  have hjU : j<U.length := by simpa only [row_length] using hj
  have hp : ((pool f X t H j).find? (fun v => decide (ValidWitness W (X.getD j []) v)))=some w :=
    (UnshapedNormalizationIdempotence.pool_first W f X t H j).symm.trans hfind
  rw [row_getD W f X t H U j hjU]
  unfold selected
  rw [hp]
  rfl
end StudentTeacher976.Adaptivity.NormalizationProjectionViaFixedPoint
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply)) :
    normalize W (normalize W f) X t H=normalize W f X t H := NormalizationProjectionViaFixedPoint.idempotent W f X t H
end
