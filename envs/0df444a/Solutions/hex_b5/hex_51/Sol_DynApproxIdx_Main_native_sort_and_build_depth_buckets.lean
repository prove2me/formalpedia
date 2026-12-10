-- Prove2me | solution 1 for DynApproxIdx.Main.native_sort_and_build_depth_buckets
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:47:19.529599+00:00
-- url     : https://prove2.me/submissions/bb580033-3b54-4dc4-94a1-15467bb62083

import Definitions.hex_b1.hex_27.Def_DynApproxIdx_Main_NativeDepthBucketBuild
import Theorems.hex_e8.hex_39.Thm_DynApproxIdx_Main_native_sort_and_project_errata_depth_tags
import Theorems.hex_af.hex_ac.Thm_DynApproxIdx_Main_native_group_sorted_numeric_errata_tags

open DynApproxIdx.Main DynApproxIdx.Main.NativeDepthBucketBuild DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000

theorem solution : NativeDepthBucketBuild.Spec := by
  constructor
  · intro m src dst a out bucket tags ids s data
    obtain ⟨i,base,u,ord,ib,sorted,bank,perm,refer,tagOrder,tagMem,ip,ot,gU,outU,lenU,keep⟩:=
      native_sort_and_project_errata_depth_tags.1 m src dst a out tags ids s data.sorting
    let keys:=NativeTagProjection.values tags ord
    have length : keys.length=ids.length := by simpa [keys,NativeTagProjection.values] using perm.length_eq
    have low:=data.sorting.numeric.scratch.1
    have headerU : u.mem (m.g+33)=bucket := (keep _ data.headerKept.1 (by omega)
      (by unfold NativeCatalogSortPass.control;omega) data.headerKept.2.1 data.headerKept.2.2.1 data.headerKept.2.2.2).trans data.header
    obtain ⟨_,_,raw⟩:=data.sorting.numeric.layout s data.sorting.state.1
    have keyFit (j : ℕ) (member : j∈keys) : j < m.R := by
      obtain ⟨r,inList,rfl⟩:=List.mem_map.mp member
      exact (raw r (data.sorting.idsFit r (perm.mem_iff.mp inList))).2
    have outHi : out+keys.length < m.R := by rw [length];exact data.sorting.outFit
    have bucketHi : bucket+3*keys.length < m.R := by rw [length];exact data.bucketHigh
    have sep : out+keys.length ≤ bucket ∨ bucket+3*keys.length ≤ out := by rw [length];exact data.projectionSep
    have source : NativeGroupNumericTags.Input m.R m.g out bucket keys u :=
      ⟨low,data.sorting.header,data.sorting.outLow,outHi,data.bucketLow,bucketHi,sep,keyFit,tagMem,gU,outU,lenU.trans length.symm,headerU⟩
    obtain ⟨j,d,jb,groups,good,reconstruct,sz,records,cursor,di,doo,frame,_⟩:=native_group_sorted_numeric_errata_tags.1
      m.R m.g out bucket keys u tagOrder source
    have count : (NativeGroupNumericTags.buckets keys).length ≤ ids.length := sz.trans_eq length
    have dataSep : base+ord.length ≤ bucket ∨ bucket+3*ids.length ≤ base := by
      rw [perm.length_eq]
      rcases bank with rfl | rfl
      · exact data.sourceSep
      · exact data.otherSep
    have srcLow : 128 ≤ base := by
      obtain ⟨_,_,a,b,_⟩:=data.sorting.fit
      rcases bank with rfl | rfl <;> assumption
    refine ⟨i+j,base,d,ord,?_,.seq sorted groups,bank,perm,?_,good,reconstruct,?_,records,cursor,di.trans ip,doo.trans ot⟩
    · rw [length] at jb
      omega
    · intro p hi
      have sep : base+p < bucket ∨ bucket+3*(NativeGroupNumericTags.buckets keys).length ≤ base+p := by omega
      exact (frame (base+p) (by omega) sep).trans (refer p hi)
    · intro p hi
      have sourceSep:=data.projectionSep
      have sep : out+p < bucket ∨ bucket+3*(NativeGroupNumericTags.buckets keys).length ≤ out+p := by rw [length] at hi;omega
      exact (frame (out+p) (by have := data.sorting.outLow;omega) sep).trans (tagMem p hi)
  · exact ⟨native_sort_and_project_errata_depth_tags.2,native_group_sorted_numeric_errata_tags.2⟩
