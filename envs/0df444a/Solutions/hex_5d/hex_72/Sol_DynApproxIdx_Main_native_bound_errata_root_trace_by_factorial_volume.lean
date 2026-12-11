-- Prove2me | solution 1 for DynApproxIdx.Main.native_bound_errata_root_trace_by_factorial_volume
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:58:22.763183+00:00
-- url     : https://prove2.me/submissions/8d4b7a15-d885-476c-a346-5182d2e88159

import Definitions.hex_a9.hex_38.Def_DynApproxIdx_Main_NativeErrataFactorialTrace
import Theorems.hex_12.hex_fd.Thm_DynApproxIdx_Main_factorial_errata_coordinate_storage
import Theorems.hex_65.hex_2a.Thm_DynApproxIdx_Main_native_bound_recursive_errata_catalog_execution
import Theorems.hex_ea.hex_2b.Thm_DynApproxIdx_Main_native_prune_empty_errata_catalog_tasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataFactorialTrace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.ErrataBuckets (Entry)
open DynApproxIdx.Main.ErrataRankCharge (rank)
open DynApproxIdx.Main.StaticBucketStorage (copiesOf storage)
open DynApproxIdx.Main.StaticCatalogWork (prepareFor)
open DynApproxIdx.Main.NativeErrataCatalogTasks (contents)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident)
open DynApproxIdx.Main.NativeErrataPruneCatalogTasks (catalogs keep)
open DynApproxIdx.Main.NativeErrataTraceCharge (rows)
open DynApproxIdx.Main.NativeErrataRunCatalogStack (pending logical)
set_option maxHeartbeats 1500000

private theorem allCopies (I : Finset ℕ) (xs : List Entry) (cover : ∀e∈xs,e.1∈I) :
    ∑ id∈I,copiesOf id xs=xs.length := by
  induction xs with
  | nil => simp [copiesOf]
  | cons x xs ih =>
    have one : ∑ id∈I,(if x.1=id then 1 else 0 : ℕ)=1 := by
      have m := cover x (by simp)
      simp [Finset.sum_ite_eq',m]
    have tail := ih (fun z hz=>cover z (List.mem_cons_of_mem _ hz))
    have step (i : ℕ) : copiesOf i (x::xs)=copiesOf i xs+(if x.1=i then 1 else 0) := by
      unfold copiesOf
      by_cases h : x.1=i <;> simp [h]
    simp only [step,Finset.sum_add_distrib,tail,one,List.length_cons]

private theorem storedFlat (id : ℕ) (dbs : List (List Entry)) :
    storage id (fun _=>1) dbs=copiesOf id dbs.flatten := by
  induction dbs with
  | nil => rfl
  | cons db dbs ih =>
    have add : copiesOf id (db++dbs.flatten)=copiesOf id db+copiesOf id dbs.flatten := by
      unfold copiesOf
      exact List.countP_append
    change copiesOf id db*1+storage id (fun _=>1) dbs=copiesOf id (db++dbs.flatten)
    rw [add,ih,Nat.mul_one]

private theorem factorialTotal (substitutions : Bool) (k reach L : ℕ) (xs : List Entry) (hk : k ≤ L) (hL : rank xs.length ≤ L) :
    (prepareFor substitutions k reach xs).flatten.length*k.factorial ≤ xs.length*(196^k*L^k) := by
  classical
  let dbs:=prepareFor substitutions k reach xs
  let ys:=dbs.flatten
  let I:=(xs.map Prod.fst).toFinset∪(ys.map Prod.fst).toFinset
  have xsSum : ∑ id∈I,copiesOf id xs=xs.length :=
    allCopies I xs (fun x hx=>Finset.mem_union.mpr (.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))))
  have ysSum : ∑ id∈I,copiesOf id ys=ys.length :=
    allCopies I ys (fun y hy=>Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩))))
  have counts (id : ℕ) : copiesOf id ys*k.factorial ≤ copiesOf id xs*(196^k*L^k) := by
    obtain ⟨total,bound⟩:=factorial_errata_coordinate_storage substitutions k reach id xs L hk hL
    rw [total,storedFlat] at bound
    exact bound
  calc
    ys.length*k.factorial=(∑id∈I,copiesOf id ys)*k.factorial := by rw [ysSum]
    _ = ∑id∈I,copiesOf id ys*k.factorial := by rw [Finset.sum_mul]
    _ ≤ ∑id∈I,copiesOf id xs*(196^k*L^k) := Finset.sum_le_sum (fun id _=>counts id)
    _ = _ := by rw [←Finset.sum_mul,xsSum]

private theorem rootBound (edit : Bool) (k r L : ℕ) (xs : List Entry) (hk : k ≤ L) (hr : rank xs.length ≤ L) :
    (contents edit (.root k r xs)).flatten.length*k.factorial ≤ xs.length*(196^k*L^k) := by
  have form : contents edit (.root k r xs)=prepareFor (!edit) k r xs := by cases edit <;> rfl
  rw [form]
  exact factorialTotal _ _ _ _ _ hk hr

theorem solution : NativeErrataFactorialTrace.Spec := by
  refine ⟨rootBound,?_⟩
  intro edit k reach L R base frame xs root sorted leaf family I s rate hk hRank task ready
  have pruned : (pending edit [root]).flatten=(contents edit (.root k reach xs)).flatten := by
    change ((catalogs edit root.task)++[]).flatten=_
    rw [List.append_nil,task]
    exact native_prune_empty_errata_catalog_tasks.2.1 _
  obtain ⟨cost,d,trace,cb,run,good,_,final,empty,di,doo⟩:=native_bound_recursive_errata_catalog_execution
    edit R base frame sorted leaf family I [] [root] s rate ready
  have total : rows edit [root]*k.factorial ≤ xs.length*(196^k*L^k) := by
    unfold rows
    rw [pruned]
    exact rootBound edit k reach L xs hk hRank
  have left : cost-1≤(26+3*rate)*rows edit [root] := by omega
  have work : (cost-1)*k.factorial≤(26+3*rate)*xs.length*(196^k*L^k) := by
    calc
      _ ≤ ((26+3*rate)*rows edit [root])*k.factorial := Nat.mul_le_mul_right _ left
      _ = (26+3*rate)*(rows edit [root]*k.factorial) := by rw [Nat.mul_assoc]
      _ ≤ (26+3*rate)*(xs.length*(196^k*L^k)) := Nat.mul_le_mul_left _ total
      _ = _ := by rw [Nat.mul_assoc]
  exact ⟨cost,d,trace,work,run,good,final,empty,di,doo⟩
