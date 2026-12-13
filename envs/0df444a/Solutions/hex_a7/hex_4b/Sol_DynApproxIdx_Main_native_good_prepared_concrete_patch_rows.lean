-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_concrete_patch_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:23:03.039669+00:00
-- url     : https://prove2.me/submissions/07a77fe7-4238-4df3-9361-bd488b07f240

import Definitions.hex_e5.hex_2d.Def_DynApproxIdx_Main_NativeGoodPreparedConcretePatchRows
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds
import Theorems.hex_f2.hex_cc.Thm_DynApproxIdx_Main_native_concrete_published_common_vocabulary
import Theorems.hex_22.hex_98.Thm_DynApproxIdx_Main_native_identify_measured_edit_layer

open DynApproxIdx.Main
open NativeGoodPreparedConcretePatchRows NativeGoodPreparedPatchScheduleBounds
open NativeGoodTextImage NativeParseLevelsNoLetter NativeGoodTextPatchSchedule
open NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule
open NativeExecuteEditLayer NativeReplacementTree NativeEditLayerMeaning NativeFaithfulExtend
open NativeConcretePublishedCommonVocabulary NativeConcretePlanPatchRows
open NativeNumericFormation NativeMeasuredSplice FixedScaleController

theorem solution : NativeGoodPreparedConcretePatchRows.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
  intro R B top wb bo bn row rb i t L e s u d words L' prepared
  obtain ⟨parseTop, rows, xs, dones, decs, names, hImage, hSchedule⟩ :=
    native_good_prepared_patch_schedule_bounds w sc M X E N C D H U ops arenas es ts coins m
      image R B top wb bo bn row rb i t L e s u d words L' prepared
  rcases hSchedule with ⟨_, hSchedule⟩
  refine ⟨parseTop, rows, xs, dones, decs, names, hImage, ?_⟩
  intro p Lbase Lmid Lnew so sn wo wn root c z baseOld baseNew hdec0 hdec hbaseOld hbaseNew hPlans
  let trees := NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  let oldRows : ℕ → List NativeReplacementTree.Row := fun j =>
    if j = 0 then baseOld else NativeConcretePlanPatchRows.oldRows (p (j-1))
  let newRows : ℕ → List NativeReplacementTree.Row := fun j =>
    if j = 0 then baseNew else NativeConcretePlanPatchRows.newRows (p (j-1))
  have hRows : ∀ j, j < H →
      (oldRows j).map (fun r => decs j r.2) =
        (NativeParsePatchSchedule.patchAt ops trees initial j).old ∧
      (newRows j).map (fun r => decs j r.2) =
        (NativeParsePatchSchedule.patchAt ops trees initial j).new := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simpa [oldRows, newRows, trees, initial] using ⟨hbaseOld, hbaseNew⟩
    · let k := j-1
      have hkj : k+1=j := by dsimp [k]; omega
      have hk : k+1 < H := by omega
      rcases hPlans k hk with ⟨hop, htree, haligned, hemitted⟩
      have hmeaning := native_identify_measured_edit_layer (p k)
        (NativeParsePatchSchedule.patchAt ops trees initial k) haligned
      have hpatch : (p k).patch = NativeParsePatchSchedule.patchAt ops trees initial (k+1) := by
        simpa [NativeParsePatchSchedule.patchAt, hop, htree] using hmeaning.1
      have hcommon := native_concrete_published_common_vocabulary (p k) (so k) (sn k)
        (wo k) (wn k) (root k) (Lmid k) (Lnew k) (c k) (z k) hemitted
      rw [hpatch] at hcommon
      have hvocab := hdec k hk
      have hold : (NativeConcretePlanPatchRows.oldRows (p k)).map (fun r => decs j r.2) =
          (NativeParsePatchSchedule.patchAt ops trees initial j).old := by
        simpa [← hkj, hvocab] using hcommon.1
      have hnew : (NativeConcretePlanPatchRows.newRows (p k)).map (fun r => decs j r.2) =
          (NativeParsePatchSchedule.patchAt ops trees initial j).new := by
        simpa [← hkj, hvocab] using hcommon.2
      constructor
      · simpa [oldRows, trees, initial, hj0, k, hkj] using hold
      · simpa [newRows, trees, initial, hj0, k, hkj] using hnew
  have hboundOld : ∀ j, j < H → (oldRows j).length ≤ initial.old.length + 2*j := by
    intro j hj
    have hs := (hSchedule j (Nat.le_of_lt hj)).2.1
    have hlen := congrArg List.length (hRows j hj).1
    have heq : (oldRows j).length = (NativeParsePatchSchedule.patchAt ops trees initial j).old.length := by
      simpa using hlen
    rw [heq]
    simpa [trees, initial] using hs
  have hboundNew : ∀ j, j < H → (newRows j).length ≤ initial.new.length + 2*j := by
    intro j hj
    have hs := (hSchedule j (Nat.le_of_lt hj)).2.2
    have hlen := congrArg List.length (hRows j hj).2
    have heq : (newRows j).length = (NativeParsePatchSchedule.patchAt ops trees initial j).new.length := by
      simpa using hlen
    rw [heq]
    simpa [trees, initial] using hs
  calc
    (∑ j ∈ Finset.range H, ((oldRows j).length + (newRows j).length)) ≤
        ∑ j ∈ Finset.range H, (initial.old.length + initial.new.length + 4*H) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < H := Finset.mem_range.mp hj
      have hold := hboundOld j hjlt
      have hnew := hboundNew j hjlt
      omega
    _ = H * (initial.old.length + initial.new.length + 4*H) := by simp
