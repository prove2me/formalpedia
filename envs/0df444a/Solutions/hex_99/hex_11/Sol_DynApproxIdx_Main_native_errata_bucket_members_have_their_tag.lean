-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_bucket_members_have_their_tag
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:23.593832+00:00
-- url     : https://prove2.me/submissions/37a9feb2-a7b9-4e4d-b96d-7b3b5aa4b072

import Definitions.hex_84.hex_f5.Def_DynApproxIdx_Main_NativeErrataBucketUniform

open DynApproxIdx.Main DynApproxIdx.Main.ErrataBuckets

private theorem uniform (tag : Entry→ℕ) (rows : List Entry) :
    ∀ b∈gather tag rows,∀ x∈b.2,tag x=b.1 := by
  induction rows with
  | nil => simp [gather]
  | cons x xs ih =>
    cases h : gather tag xs with
    | nil =>
      rw [gather,h]
      intro b hb y hy
      rcases List.mem_singleton.mp hb with rfl
      rcases List.mem_singleton.mp hy with rfl
      rfl
    | cons hd tail =>
      obtain ⟨depth,keys⟩:=hd
      rw [h] at ih
      rw [gather,h]
      change ∀ b∈(if tag x=depth then (depth,x::keys)::tail else (tag x,[x])::(depth,keys)::tail),∀ y∈b.2,tag y=b.1
      by_cases same : tag x=depth
      · simp only [same,if_pos]
        intro b hb y hy
        rcases List.mem_cons.mp hb with rfl | rest
        · rcases List.mem_cons.mp hy with rfl | inside
          · exact same
          · exact ih (depth,keys) (by simp) y inside
        · exact ih b (List.mem_cons_of_mem _ rest) y hy
      · rw [if_neg same]
        intro b hb y hy
        rcases List.mem_cons.mp hb with rfl | rest
        · rcases List.mem_singleton.mp hy with rfl
          rfl
        · exact ih b rest y hy

theorem solution : NativeErrataBucketUniform.Spec := by
  intro tag rows
  exact uniform tag _
