-- Prove2me | solution 1 for DynApproxIdx.Main.native_merge_frozen_record_offsets
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:42:42.225279+00:00
-- url     : https://prove2.me/submissions/7123d7ce-ce9d-4b90-b1e2-a5ba3065b4a6

import Definitions.hex_ab.hex_03.Def_DynApproxIdx_Main_NativeMergeFrozenRecords
import Theorems.hex_62.hex_ab.Thm_DynApproxIdx_Main_native_compare_materialized_errata_tags
import Theorems.hex_95.hex_b2.Thm_DynApproxIdx_Main_native_merge_sorted_catalog_references

open DynApproxIdx.Main DynApproxIdx.Main.NativeMergeFrozenRecords DynApproxIdx.Main.NativeMergeCatalog
open DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.FrozenAnchorCompaction
open DynApproxIdx.Main.FrozenAnchorBlocks (Ref)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]

private theorem preserve (R g base n j x : ℕ) (tag : ℕ→ℕ) (s : NatState)
    (valid : (model R g base n tag).valid s) (h25 : j≠g+25) (h30 : j≠g+30)
    (away : outside base n j) : (model R g base n tag).valid (s.put j x) := by
  obtain ⟨baseAt,countAt,tagAt⟩:=valid
  refine ⟨(updateAway _ _ _ _ h30.symm).trans baseAt,(updateAway _ _ _ _ h25.symm).trans countAt,?_⟩
  intro i hi
  exact (updateAway _ _ _ _ (by unfold outside at away;omega)).trans (tagAt i hi)

private theorem compareEntry (R g base n : ℕ) (tag : ℕ→ℕ) (decode : ℕ→Ref) (a b : ℕ)
    (ha : a+1 < n) (hb : b+1 < n) :
    decide ((model R g base n tag).key a ≤ (model R g base n tag).key b) =
      ordered (entry tag decode a) (entry tag decode b) := by
  have le : (model R g base n tag).key a ≤ (model R g base n tag).key b ↔
      (entry tag decode a).1 ≤ (entry tag decode b).1 := by
    change [tag (a%n)] ≤ [tag (b%n)] ↔ tag a ≤ tag b
    rw [Nat.mod_eq_of_lt (by omega : a<n),Nat.mod_eq_of_lt (by omega : b<n),
      le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq,le_iff_lt_or_eq]
    simp
  exact decide_eq_decide.mpr le

private theorem decodedMerge (R g base n : ℕ) (tag : ℕ→ℕ) (decode : ℕ→Ref)
    (xs ys : List ℕ) (left : ∀j∈xs,j+1 < n) (right : ∀j∈ys,j+1 < n) :
    ((model R g base n tag).merge xs ys).map (entry tag decode) =
      List.merge (xs.map (entry tag decode)) (ys.map (entry tag decode)) ordered := by
  apply List.map_merge
  intro a ha b hb
  exact compareEntry R g base n tag decode a b (left a ha) (right b hb)

theorem solution : NativeMergeFrozenRecords.Spec := by
  constructor
  · intro R g base n l r q tag decode xs ys s ready
    obtain ⟨baseLo,baseFit,gLo,gFit,positive⟩:=ready.shape
    let m:=model R g base n tag
    have low (j : ℕ) (hj : j<128) : j≠g+25 ∧ j≠g+30 ∧ outside base n j :=
      ⟨by omega,by omega,.inl (by omega)⟩
    have frame (j : ℕ) (hj : j=g+12) : j≠g+25 ∧ j≠g+30 ∧ outside base n j := by
      have sep := ready.separation
      exact ⟨by omega,by omega,by unfold outside;omega⟩
    have stable : Stable m := by
      intro u p x ok modifiable
      have disjoint : p≠g+25 ∧ p≠g+30 ∧ outside base n p := by
        rcases modifiable with h|h|h|h
        · exact low _ (by omega)
        · exact low _ (by omega)
        · exact frame _ h
        · exact ⟨h.2.1,h.2.2,h.1⟩
      exact preserve R g base n p x tag u ok disjoint.1 disjoint.2.1 disjoint.2.2
    have compare : NativeNumericTagOrder.Input m base n tag := by
      refine ⟨baseLo,baseFit,⟨gLo,gFit⟩,positive,rfl,le_rfl,fun _=>rfl,?_,?_,?_⟩
      · intro u x ok
        obtain ⟨a,b,c⟩:=low 22 (by decide)
        exact preserve R g base n 22 x tag u ok a b c
      · unfold m model Model.kept
        simp
        omega
      · intro u ok
        exact ⟨ok.1,ok.2.1,fun j hj=>⟨ok.2.2 j hj,ready.fit j hj⟩⟩
    have oracle := (native_compare_materialized_errata_tags m base n tag compare).1
    obtain ⟨t,d,time,work,remaining,out,input,output,kept⟩:=
      native_merge_sorted_catalog_references.1 m l r q xs ys s stable oracle ready.layout ready.input
    refine ⟨t,d,m.merge xs ys,time,work,decodedMerge R g base n tag decode xs ys ready.incidence.1 ready.incidence.2,
      by simp [Model.merge],out,?_,input,output,fun j hj neq safe=>kept j hj hj neq safe⟩
    simpa [count,Nat.add_assoc] using remaining
  · have cmp : NativeNumericTagOrder.program.room := by
      dsimp [NativeNumericTagOrder.program,NativeNumericTagOrder.readTag,NativeRopePrefix.value,NativeRopePrefix.slot,Cmd.room,Expr.need]
      decide
    exact native_merge_sorted_catalog_references.2 _ cmp
