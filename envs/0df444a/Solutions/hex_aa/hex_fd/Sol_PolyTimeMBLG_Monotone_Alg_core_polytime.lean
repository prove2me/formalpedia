-- Prove2me | solution 1 for PolyTimeMBLG.Monotone.Alg.core_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:10.175314+00:00
-- url     : https://prove2.me/submissions/0c414c98-9f7d-4139-ad79-92ebee9b10b6

import Mathlib
import Definitions.hex_56.hex_f6.Def_PolyTimeMBLG_Monotone_MinCountGenerator
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString

namespace PolyTimeMBLG.Monotone.Alg.CPAux

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem setBit_pt (b : Bool) : ComputableTidilyInPolyTime (fun p : List Bool × ℕ => setBit p.1 p.2 b)
    (encPair encBits encUnary) encBits := by
  unfold setBit
  fun_prop

@[fun_prop] theorem setBit_pt' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool} {j : γ → ℕ} (b : Bool)
    (hx : ComputableTidilyInPolyTime x encIn encBits) (hj : ComputableTidilyInPolyTime j encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => setBit (x a) (j a) b) encIn encBits :=
  (setBit_pt b).comp (hx.prod hj)

theorem ups_pt : ComputableTidilyInPolyTime ups encBits (encList encBits) := by
  unfold ups
  fun_prop

theorem downs_pt : ComputableTidilyInPolyTime downs encBits (encList encBits) := by
  unfold downs
  fun_prop

@[fun_prop] theorem ups_pt' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool}
    (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => ups (x a)) encIn (encList encBits) := ups_pt.comp hx

@[fun_prop] theorem downs_pt' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool}
    (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => downs (x a)) encIn (encList encBits) := downs_pt.comp hx

theorem safeCands_pt : ComputableTidilyInPolyTime safeCands (encList encBits) (encList encBits) := by
  unfold safeCands
  fun_prop

theorem maxCands_pt : ComputableTidilyInPolyTime (fun p : ℕ × List (List Bool) => maxCands p.1 p.2)
    (encPair encUnary (encList encBits)) (encList encBits) := by
  unfold maxCands
  have hrep : ComputableTidilyInPolyTime (fun p : ℕ × List (List Bool) => List.replicate p.1 true)
      (encPair encUnary (encList encBits)) encBits :=
    (bitsReplicate true).comp (fst _ _)
  have hl : ComputableTidilyInPolyTime
      (fun p : ℕ × List (List Bool) => List.replicate p.1 true :: List.flatMap downs p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by fun_prop
  exact filterWithInput hl (by fun_prop)

theorem pickMin_pt : ComputableTidilyInPolyTime
    (fun p : (List (List Bool) × List Bool) × List (List Bool) => pickMin p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encBits) encBits) (encList encBits)) encBits := by
  unfold pickMin
  fun_prop

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem safeCands_pt' {S : γ → List (List Bool)}
    (hS : ComputableTidilyInPolyTime S encIn (encList encBits)) :
    ComputableTidilyInPolyTime (fun a => safeCands (S a)) encIn (encList encBits) :=
  safeCands_pt.comp hS

@[fun_prop] theorem maxCands_pt' {n : γ → ℕ} {S : γ → List (List Bool)}
    (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hS : ComputableTidilyInPolyTime S encIn (encList encBits)) :
    ComputableTidilyInPolyTime (fun a => maxCands (n a) (S a)) encIn (encList encBits) :=
  maxCands_pt.comp (hn.prod hS)

@[fun_prop] theorem pickMin_pt' {h : γ → List (List Bool)} {d : γ → List Bool}
    {c : γ → List (List Bool)}
    (hh : ComputableTidilyInPolyTime h encIn (encList encBits))
    (hd : ComputableTidilyInPolyTime d encIn encBits)
    (hc : ComputableTidilyInPolyTime c encIn (encList encBits)) :
    ComputableTidilyInPolyTime (fun a => pickMin (h a) (d a) (c a)) encIn encBits :=
  pickMin_pt.comp ((hh.prod hd).prod hc)

@[fun_prop] theorem rep_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => List.replicate (n a) true) encIn encBits :=
  (bitsReplicate true).comp hn

theorem chooseOut_pt : ComputableTidilyInPolyTime
    (fun p : (ℕ × List (List Bool)) × List (List Bool) => chooseOut p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList encBits)) (encList encBits)) encBits := by
  unfold chooseOut
  fun_prop

theorem histStep_pt : ComputableTidilyInPolyTime
    (fun p : ((ℕ × List (List Bool)) × List (List Bool)) × ℕ => histStep p.1.1 p.1.2 p.2)
    (encPair (encPair (encPair encUnary (encList encBits)) (encList encBits)) encUnary)
    (encList encBits) := by
  unfold histStep
  fun_prop

theorem setBit_length (x : List Bool) (j : ℕ) (b : Bool) (hj : j < x.length) :
    (setBit x j b).length = x.length := by
  unfold setBit
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

theorem mem_downs_length {x y : List Bool} (hy : y ∈ downs x) : y.length = x.length := by
  unfold downs at hy
  simp only [List.mem_map, List.mem_filter, List.mem_range] at hy
  obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hy
  exact setBit_length x j false hj

theorem mem_maxCands_length {n : ℕ} {S : List (List Bool)} {y : List Bool}
    (hy : y ∈ maxCands n S) : y.length = n ∨ ∃ x ∈ S, y.length = x.length := by
  unfold maxCands at hy
  have hy' := (List.mem_filter.1 hy).1
  rcases List.mem_cons.1 hy' with rfl | h
  · left; simp
  · right
    obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 h
    exact ⟨x, hx, mem_downs_length hyx⟩

theorem pickMin_mem (hist : List (List Bool)) (d : List Bool) (c : List (List Bool)) :
    pickMin hist d c ∈ c ∨ pickMin hist d c = d := by
  unfold pickMin
  cases h : c.find? (fun y => c.all (fun z => decide (hist.count y ≤ hist.count z))) with
  | none => right; rfl
  | some y => left; exact List.mem_of_find?_eq_some h

theorem frame_le_encList {l : List (List Bool)} {x : List Bool} (hx : x ∈ l) :
    2 * x.length + 1 ≤ (encList encBits l).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 hx with rfl | h
    · simp
    · have := ih h; omega

theorem encList_append' (a b : List (List Bool)) :
    encList encBits (a ++ b) = encList encBits a ++ encList encBits b := by
  induction a with
  | nil => simp
  | cons x a ih => simp [encList_cons, ih]

theorem histStep_growth (p : ℕ × List (List Bool)) (hist : List (List Bool)) (i : ℕ) :
    (encList encBits (histStep p hist i)).length ≤
      (encList encBits hist).length + (2 * (encPair encUnary (encList encBits) p).length + 1) := by
  unfold histStep
  split
  · have hin : (encPair encUnary (encList encBits) p).length =
        2 * p.1 + 1 + (encList encBits p.2).length := by
      simp [encPair_apply, List.length_append, length_frame]
    have hlen : (pickMin hist (List.replicate p.1 true) (maxCands p.1 (p.2.take i))).length ≤
        (encPair encUnary (encList encBits) p).length := by
      rcases pickMin_mem hist (List.replicate p.1 true) (maxCands p.1 (p.2.take i)) with h | h
      · rcases mem_maxCands_length h with h1 | ⟨x, hx, h1⟩
        · omega
        · have := frame_le_encList (List.mem_of_mem_take hx); omega
      · rw [h]; simp; omega
    have : (encList encBits [pickMin hist (List.replicate p.1 true) (maxCands p.1 (p.2.take i))]).length
        = 2 * (pickMin hist (List.replicate p.1 true) (maxCands p.1 (p.2.take i))).length + 1 := by
      simp [length_frame]
    have h2 : (encList encBits (hist ++ [pickMin hist (List.replicate p.1 true) (maxCands p.1 (p.2.take i))])).length
        = (encList encBits hist).length + (encList encBits [pickMin hist (List.replicate p.1 true) (maxCands p.1 (p.2.take i))]).length := by
      rw [encList_append', List.length_append]
    omega
  · omega

theorem histOf_pt : ComputableTidilyInPolyTime
    (fun p : ℕ × List (List Bool) => (List.range p.2.length).foldl (histStep p) [])
    (encPair encUnary (encList encBits)) (encList encBits) := by
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (const []) ⟨by fun_prop, histStep_pt, inferInstance, inferInstance⟩
    (growth := fun p => 2 * (encPair encUnary (encList encBits) p).length + 1)
    ⟨?_, fun p hist i _ => histStep_growth p hist i⟩
  exact ((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 1)

theorem core_pt : ComputableTidilyInPolyTime (fun p : ℕ × List (List Bool) => core p.1 p.2)
    (encPair encUnary (encList encBits)) encBits := by
  have h := chooseOut_pt.comp ((id' (encIn := encPair encUnary (encList encBits))).prod histOf_pt)
  convert h using 1
  funext p
  rfl

end PolyTimeMBLG.Monotone.Alg.CPAux

open PolyTimeMBLG.Monotone.Alg Turing.MultiTapeTM in
theorem solution :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => core p.1 p.2)
      (encPair encUnary (encList encBits)) encBits :=
  CPAux.core_pt.computableInPolyTime
