-- Prove2me | solution 1 for DynApproxIdx.Main.native_overhang_query_uses_one_short_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:58:15.408251+00:00
-- url     : https://prove2.me/submissions/cdfa0507-cb76-4aa1-8c1a-5e93b8fbf5bf

import Definitions.hex_2e.hex_dd.Def_DynApproxIdx_Main_NativeOverhangWindow
import Theorems.hex_12.hex_5e.Thm_DynApproxIdx_Main_native_exact_short_window_reporting
open DynApproxIdx.Main DynApproxIdx.Main.NativeOverhangWindow
open DynApproxIdx.Main.NativeApproximateWindow (answers)
open DynApproxIdx.Main.NativeEmitQueryBuffer (chosen)

private theorem fullWindow (k : ℕ) (P T : List ℕ) (κ : QKind) (j : ℕ) :
    j∈windowStarts k P T κ 0 T.length ↔ j∈queryPositions k P T κ := by
  classical
  have full : PMEdits.Main.frag T 0 T.length=T := by simp [PMEdits.Main.frag]
  have bounded : j∈queryPositions k P T κ → j≤T.length := by
    cases κ with
    | oneH | allH =>
      intro h
      have lo : j+P.length≤T.length := h.1
      omega
    | oneE | allE => exact fun h=>h.1
  simp only [windowStarts,Nat.zero_le,and_self,if_true,full,Nat.zero_add,Finset.image_id',occurrenceStarts,
    Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h=>h.2,fun h=>⟨by have := bounded h;omega,h⟩⟩

private theorem fromMembership (k : ℕ) (P T : List ℕ) (κ : QKind) (out : List ℕ)
    (nodup : out.Nodup) (image : ∀j,j∈out ↔ j∈queryPositions k P T κ) :
    AnswerOK k P T (chosen (reportingKind κ) out) κ := by
  classical
  cases κ with
  | allH | allE => exact ⟨nodup,image⟩
  | oneH =>
    cases out with
    | nil =>
      apply Or.inl
      refine ⟨rfl,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro j h
      simpa using (image j).mpr h
    | cons h out => exact Or.inr ⟨h,(image h).mp (List.mem_cons_self),rfl⟩
  | oneE =>
    cases out with
    | nil =>
      apply Or.inl
      refine ⟨rfl,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro j h
      simpa using (image j).mpr h
    | cons h out => exact Or.inr ⟨h,(image h).mp (List.mem_cons_self),rfl⟩

theorem solution : NativeOverhangWindow.Spec := by
  intro k P T κ hard short out
  classical
  have cover : T.length-0≤P.length+3*k := by omega
  obtain ⟨distinct,window⟩:=native_exact_short_window_reporting.2.2 k P T κ 0 T.length hard le_rfl cover
  have truth (j : ℕ) : j∈out ↔ j∈queryPositions k P T κ := by
    change j∈answers k P T κ 0 T.length ↔ _
    rw [←List.mem_toFinset,window,fullWindow]
  have count : (ShortWindow.candidates P.length k 0 T.length).length≤k := by
    simp only [ShortWindow.candidates,Nat.zero_add]
    split <;> simp only [List.length_map,List.length_range,List.length_nil] <;> omega
  have bound : out.length≤k := (List.length_filter_le _ _).trans count
  have indices (j : ℕ) (hj : j∈out) : j≤T.length := by
    have mem := (truth j).mp hj
    cases κ with
    | oneH | allH =>
      have lo : j+P.length≤T.length := mem.1
      omega
    | oneE | allE => exact mem.1
  exact ⟨distinct,bound,indices,fromMembership k P T κ out distinct truth⟩
