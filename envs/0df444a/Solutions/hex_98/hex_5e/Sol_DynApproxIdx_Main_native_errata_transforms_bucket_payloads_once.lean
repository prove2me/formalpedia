-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_transforms_bucket_payloads_once
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:31.300131+00:00
-- url     : https://prove2.me/submissions/747c7e36-4a52-46e4-98a6-10ca05843b41

import Definitions.hex_84.hex_55.Def_DynApproxIdx_Main_NativeErrataTransformBuckets

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTransformBuckets
open DynApproxIdx.Main.ErrataBuckets (Bucket weights contentsOf grouped)
open DynApproxIdx.Main.BatchedErrata (transform)
open DynApproxIdx.Main.NativeErrataPayloadRanks (extent)

theorem solution : NativeErrataTransformBuckets.Spec := by
  intro f bs
  have lookup (key : ℕ) : contentsOf (rows f bs) key=transform f (contentsOf bs key) := by
    induction bs with
    | nil => rfl
    | cons b tail ih =>
      obtain ⟨k,rs⟩:=b
      by_cases h : key=k
      · subst k
        simp [rows,contentsOf,List.lookup]
      · have no : (key == k)=false := by simpa using h
        simp only [rows,List.map_cons,contentsOf,List.lookup,no] at ih ⊢
        exact ih
  refine ⟨lookup,?_,?_,?_⟩
  · intro pieces
    induction pieces with
    | nil => rfl
    | cons piece rest ih =>
      simp only [grouped,List.flatMap_cons] at ih ⊢
      rw [lookup,ih]
      exact (List.flatMap_append ..).symm
  · clear lookup
    induction bs with
    | nil => rfl
    | cons b tail ih =>
      cases b
      simp [rows,extent,transform,List.flatMap_append] at ih ⊢
      exact ih
  · simp [rows,weights,List.map_map,Function.comp_def]
