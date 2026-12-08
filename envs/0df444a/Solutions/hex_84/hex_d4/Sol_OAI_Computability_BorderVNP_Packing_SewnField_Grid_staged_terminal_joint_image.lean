-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Packing.SewnField.Grid.staged_terminal_joint_image
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:22:22.720252+00:00
-- url     : https://prove2.me/submissions/972ddcca-5d57-4de7-ba17-90b1556e1f87

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
import Theorems.hex_80.hex_a3.Thm_OAI_Computability_BorderVNP_Packing_SewnField_Grid_physicalOperands_image
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.FiniteSewnFieldRuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

private theorem start_idem {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    start label (start label k) = start label k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

private theorem label_start {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    label k = label (start label k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

private theorem interval_agrees {old next : ℕ} (read : Fin old → Option (Fin next)) (last : Fin old)
    (i : ℕ) (hi : i < (interval read last).width) (k : Fin old) (hk : k.val = (interval read last).oldStart+i) :
    (read k).map Fin.val = (interval read last).source.map (·+i) := by
  let l := runStart read last
  have hl : l.val ≤ last.val := start_le _ _
  change i < last.val+1-l.val at hi
  change k.val = l.val+i at hk
  have hkey : start (slope read) k.val = l.val := by
    apply le_antisymm
    · exact start_mono (slope read) (by omega : k.val ≤ last.val)
    · calc
        l.val = start (slope read) l.val := (start_idem (slope read) last.val).symm
        _ ≤ start (slope read) k.val := start_mono (slope read) (by omega : l.val ≤ k.val)
  have lab := label_start (slope read) k.val
  rw [hkey] at lab
  simp only [slope,k.isLt,l.isLt,dite_true,Fin.eta] at lab
  change (read k).map Fin.val = ((read l).map Fin.val).map (·+i)
  cases ha : read k <;> cases hb : read l <;> simp_all [Option.map_some,Option.map_none]
  omega

/-- The maximal intervals are a complete in-bounds cover of the actual
partial lane map, for all widths including zero. -/
theorem intervals_cover {old next : ℕ} (read : Fin old → Option (Fin next)) : Covers (intervals read) read := by
  have getLast (p : Interval) (hp : p ∈ intervals read) : ∃ j : Fin old, interval read j = p := by
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hp
    exact ⟨j,hj⟩
  constructor
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    have h := start_le (slope read) j.val
    have hb := j.isLt
    simp only [interval,runStart]
    omega
  · intro p hp z hz
    obtain ⟨j,rfl⟩ := getLast p hp
    let l := runStart read j
    have hl : l.val ≤ j.val := start_le _ _
    have q := interval_agrees read j (j.val-l.val) (by change j.val-l.val < j.val+1-l.val; omega)
      j (by change j.val=l.val+(j.val-l.val); omega)
    rw [hz] at q
    cases hj : read j with
    | none => simp [hj] at q
    | some a =>
      simp [hj] at q
      have ha := a.isLt
      change z+(j.val+1-l.val) ≤ next
      omega
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    exact interval_agrees read j
  · intro k
    let members := Finset.univ.filter (fun j : Fin old => runStart read j = runStart read k)
    have hk : k ∈ members := by simp [members]
    let last := members.max' ⟨k,hk⟩
    have same : runStart read last = runStart read k := (Finset.mem_filter.mp (members.max'_mem ⟨k,hk⟩)).2
    have lastMem : interval read last ∈ intervals read := by
      apply List.mem_map.mpr
      refine ⟨last,(Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩),rfl⟩
      intro j hj
      exact members.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans same⟩)
    have hk' : k.val ≤ last.val := members.le_max' k hk
    have hl : (runStart read last).val ≤ k.val := same ▸ start_le (slope read) k.val
    refine ⟨interval read last,lastMem,k.val-(runStart read last).val,?_,?_⟩
    · change k.val-(runStart read last).val < last.val+1-(runStart read last).val
      omega
    · exact (Nat.add_sub_of_le hl).symm

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldStaging
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open CellSparse Inherited
open scoped BigOperators Classical

/-- The actual records appear in old-to-new order and each interval has one descriptor. -/
theorem stage_rows (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).rows = s.rows ++ runs.map (Interval.record s) := by
  simp [stage,Site.rows,List.flatten_append]

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentPairSpec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

/-- The endpoints of a joined descriptor are those of its last fragment. -/
theorem Parsed.join_fits {a b : Parsed} (same : a.compatible b) {w : ℕ} (hb : b.Fits w) : (a.join b).Fits w := by
  obtain ⟨_,old,source⟩ := same
  constructor
  · change a.run.oldStart + (a.run.width+b.run.width) < _
    rw [←Nat.add_assoc,old]
    exact hb.1
  · intro j h
    change a.run.source = some j at h
    rw [h,Option.map_some] at source
    exact (Nat.add_assoc j a.run.width b.run.width).symm ▸ hb.2 _ source.symm

/-- Every maximal run produced by the sparse fold fits when its original fragments fit. -/
theorem coalesce_fits {xs : List Parsed} {w : ℕ} (h : ∀ r ∈ xs, r.Fits w) : ∀ r ∈ coalesce xs, r.Fits w := by
  induction xs with
  | nil => simp [coalesce]
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    change ∀ r ∈ prepend a (coalesce xs), r.Fits w
    generalize eqn : coalesce xs = bs at ht ⊢
    cases bs with
    | nil => simpa only [prepend,List.mem_singleton,forall_eq] using ha
    | cons b bs =>
      by_cases e : a.compatible b
      · simp only [prepend,ite_eq_left e,List.mem_cons,forall_eq_or_imp]
        exact ⟨Parsed.join_fits e (ht b (List.mem_cons_self ..)),fun r hr => ht r (List.mem_cons_of_mem _ hr)⟩
      · simpa only [prepend,ite_eq_right e,List.mem_cons,forall_eq_or_imp] using And.intro ha ht

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentPairTest
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.PairGate

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {w : ℕ}

private theorem loaded_bit (x : Raw w → Bool) (i : Mid w) :
    (loaded w).eval x i = (loadBit i).eval x := by
  rw [loaded, Frame.step_eval]
  exact congrArg ((loadBit i).eval) (funext (Frame.initial_eval id x))

private theorem flag_value (x : Raw w → Bool) (b t : Bool) :
    (flag b t).eval ((loaded w).eval x) = x (b,.inl t) :=
  loaded_bit x (.inl (b,.inl t))

private theorem raw_value (x : Raw w → Bool) (b : Bool) (k : Fin 4) :
    wordValue ((loaded w).eval x) (rawWord b k) = word (fun j => x (b,j)) k := by
  apply congrArg value
  exact funext fun j => loaded_bit x (.inl (b,.inr (k,j)))

/-- A representable staged sum decodes to the full sum of its two original fields. -/
theorem sum_value (x : Raw w → Bool) (k : Fin 3)
    (h : word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 < 2^w) :
    wordValue ((loaded w).eval x) (sumWord k) =
      word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 := by
  calc
    _ = wordValue x (addWord (inputWord false k.succ) (inputWord (decide (k=1)) 2)) := by
      apply congrArg value
      exact funext fun j => loaded_bit x (.inr (k,j))
    _ = _ := addWord_value x _ _ h

private theorem sameSource_iff (x : Raw w → Bool)
    (fit : (parseRow (fun j => x (false,j))).Fits w) :
    sameSource.eval ((loaded w).eval x) = true ↔
      (parseRow (fun j => x (false,j))).run.source.map
        (· + (parseRow (fun j => x (false,j))).run.width) =
      (parseRow (fun j => x (true,j))).run.source := by
  simp only [sameSource, StatementCircuit.Expr.eval, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', flag_value, OAI.Computability.BorderVNP.ParseRecords.eqWord_eval, raw_value, parseRow]
  by_cases hl : x (false,.inl true) = true
  · by_cases hr : x (true,.inl true) = true
    · have hs := fit.2 (word (fun j => x (false,j)) 3) (by simp [parseRow,hl])
      simp [hl,hr,sum_value x 2 hs]
    · simp [hl,hr]
  · by_cases hr : x (true,.inl true) = true <;> simp [hl,hr,Bool.eq_false_iff]

/-- The physical Boolean test recognizes exactly two live compatible fragments. -/
theorem merge_iff (x : Raw w → Bool)
    (fits : ∀ b : Bool, ∀ a ∈ read (fun j => x (b,j)), a.Fits w) :
    merge.eval ((loaded w).eval x) = true ↔
      x (false,.inl false) = true ∧ x (true,.inl false) = true ∧
      (parseRow (fun j => x (false,j))).compatible (parseRow (fun j => x (true,j))) := by
  simp only [merge, StatementCircuit.Expr.eval, Bool.and_eq_true, flag_value, OAI.Computability.BorderVNP.ParseRecords.eqWord_eval,
    raw_value]
  by_cases hl : x (false,.inl false) = true
  · have hf := fits false (parseRow (fun j => x (false,j))) (by simp [read,hl])
    rw [sum_value x 0 hf.1, sameSource_iff x hf]
    rfl
  · simp [hl]

end Packing.SewnField.Fragment.PairGate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentCanonical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

private theorem flags (x : Pin n w → Bool) (i : Fin n) (b : Bool) :
    (canonical n w).eval x (i,.inl b) = x (i,.inl b) := by
  simp [canonical,zeroClamp,StatementCircuit.Expr.eval]

private theorem values (x : Pin n w → Bool) (i : Fin n) (k : Fin 4) :
    word (fun j => (canonical n w).eval x (i,j)) k =
      if k=3 ∧ x (i,.inl true)=false then 0 else word (fun j => x (i,j)) k := by
  have zero : ∀ w, value (fun _ : Fin w => false) = 0 := by
    intro w
    induction w with
    | zero => rfl
    | succ w ih => simpa [value] using ih
  by_cases hk : k=3 <;> cases hb : x (i,.inl true) <;>
    simp [word,canonical,zeroClamp,StatementCircuit.Expr.eval,hk,hb,zero]

/-- Clearing the ignored physical operand preserves the entire decoded chronology. -/
theorem canonical_list (x : Pin n w → Bool) : list ((canonical n w).eval x) = list x := by
  apply List.filterMap_congr
  intro i _
  simp only [active,parse,parseRow,flags,values]
  have h₀ : (0 : Fin 4) ≠ 3 := by decide
  have h₁ : (1 : Fin 4) ≠ 3 := by decide
  have h₂ : (2 : Fin 4) ≠ 3 := by decide
  by_cases h : x (i,.inl true) = true <;> simp [h,h₀,h₁,h₂]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))

/-- The decoded chronological input splits at the first reserved slot. -/
theorem list_cons (x : Pin (n+1) w → Bool) :
    list x = (read (fun j => x (0,j))).toList ++ list (tail x) := by
  simp only [list,List.finRange_succ,List.filterMap_cons,List.filterMap_map,Function.comp_def]
  cases h : x (0,.inl false) <;> simp [active,read,h,tail,parse] <;> rfl

private theorem advance_bit (prior : Frame (Pin (n+1) w) (Pin (n+1) w)) (x : Pin (n+2) w → Bool) :
    let y := prior.eval (tail x)
    let joined := p.eval (input x y)
    ∀ i : Fin (n+2), ∀ j, (advance p prior).eval x (i,j) =
      Fin.cases (joined (false,j)) (fun k => Fin.cases (joined (true,j)) (fun r => y (r.succ,j)) k) i := by
  intro y joined i j
  let f := prior.subst (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2)))
  have prev (r : Pin (n+1) w) : f.eval x r = y r := by
    have eqn : (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2))).eval x = tail x :=
      funext (Frame.initial_eval _ _)
    exact (Frame.subst_eval ..).trans (congrArg (fun a => prior.eval a r) eqn)
  have dat : (Frame.initial (pairInput (w := w) (n := n))).eval (f.withInput.eval x) = input x y := by
    funext z
    rcases z with ⟨b,j⟩
    cases b <;> simp [pairInput,input,Frame.initial_eval,prev]
  have bit (b : Bool) : (p.subst (Frame.initial (pairInput (n := n)))).eval (f.withInput.eval x) (b,j) =
      joined (b,j) := by rw [Frame.subst_eval,dat]
  rw [advance,Frame.subst_eval]
  change ((p.subst (Frame.initial (pairInput (n := n)))).withInput.select deliver).eval (f.withInput.eval x) (i,j) = _
  induction i using Fin.cases with
  | zero => simpa only [deliver,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit false
  | succ i =>
    induction i using Fin.cases with
    | zero => simpa only [deliver,Fin.cases_succ,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit true
    | succ r => simpa only [deliver,Fin.cases_succ,Frame.select_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr] using prev (r.succ,j)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))

private theorem list_mem (x : Pin n w → Bool) (i : Fin n) {a : Parsed}
    (ha : a ∈ read (fun j => x (i,j))) : a ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,ha⟩

private theorem no_rows (x : Pin (n+1) w → Bool) (hc : Compact x) (h : active x 0 = false) : list x = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro i _
  have dead : active x i = false := by
    by_contra! live
    exact Bool.noConfusion (h.symm.trans (hc 0 i (Fin.zero_le _) (Bool.eq_true_of_not_eq_false live)))
  simp only [dead,Bool.false_eq_true,ite_false]

private theorem tail_compact (x : Pin (n+1) w → Bool) (hc : Compact x) : Compact (tail x) :=
  fun i j h => hc i.succ j.succ (Fin.succ_le_succ_iff.mpr h)

private theorem absorb_front (a b : Option Parsed) : (absorb a b).1.isSome = a.isSome := by
  cases a <;> cases b <;> simp [absorb,apply_ite Prod.fst,apply_ite Option.isSome]

private theorem absorb_list (a b : Option Parsed) (rest : List Parsed) (empty : b=none → rest=[]) :
    (absorb a b).1.toList ++ ((absorb a b).2.toList ++ rest) =
      a.elim (b.toList ++ rest) (fun r => prepend r (b.toList ++ rest)) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rw [empty rfl]; rfl
    | some b => by_cases h : a.compatible b <;> simp [absorb,prepend,h]

private theorem read_flag (x : Column w → Bool) : (read x).isSome = x (.inl false) := by
  cases h : x (.inl false) <;> simp [read,h]

private theorem identity_eval (x : Pin n w → Bool) : (Frame.initial (id : Pin n w → _)).eval x = x :=
  funext (Frame.initial_eval _ _)

/-- Every enabled output is one maximal run, in the old-lane order of the sorted
positive source, and the first source position is retained whenever it is live. -/
theorem scan_state (hp : PairSpec p) (n : ℕ) (x : Pin n w → Bool) (hc : Compact x)
    (fit : ∀ a ∈ list x, a.Fits w) :
    list ((scan p n).eval x) = coalesce (list x) ∧
      ∀ i : Fin n, i.val = 0 → active ((scan p n).eval x) i = active x i := by
  induction n with
  | zero => exact ⟨rfl,fun i => i.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [scan,identity_eval]
      refine ⟨?_,fun _ _ => rfl⟩
      rw [list_cons]
      change _ ++ [] = coalesce (_ ++ [])
      cases read (fun j => x (0,j)) <;> rfl
    | succ n =>
      let xx := tail x
      let y := (scan p (n+1)).eval xx
      let z := (scan p (n+2)).eval x
      let u := input x y
      let a := read (fun j => x (0,j))
      let b := read (fun j => y (0,j))
      have priorImage := ih xx (tail_compact x hc) (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr))
      have raw : (∀ k : Bool, ∀ t ∈ read (fun j => u (k,j)), t.Fits w) := by
        rintro (_|_) t h
        · exact fit t (list_mem x 0 h)
        · exact coalesce_fits (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr)) t
            (priorImage.1 ▸ list_mem y 0 h)
      have update := hp u raw
      have same := advance_bit p (scan p (n+1)) x
      have left : (fun j => z (0,j)) = (fun j => p.eval u (false,j)) :=
        funext (same 0)
      have right : (fun j => z ((0 : Fin (n+1)).succ,j)) = (fun j => p.eval u (true,j)) :=
        funext (same (0 : Fin (n+1)).succ)
      have later : tail (tail z) = tail y := by
        funext q
        exact same q.1.succ.succ q.2
      have pairEq : (read (fun j => z (0,j)),read (fun j => (tail z) (0,j))) = absorb a b := by
        change (read (fun j => z (0,j)),read (fun j => z ((0 : Fin (n+1)).succ,j))) = _
        rw [left,right]
        exact update
      have lh : read (fun j => z (0,j)) = (absorb a b).1 := congrArg Prod.fst pairEq
      have rh : read (fun j => (tail z) (0,j)) = (absorb a b).2 := congrArg Prod.snd pairEq
      have head : active z 0 = active x 0 := by
        simpa only [a,read_flag,active] using (congrArg Option.isSome (congrArg Prod.fst pairEq)).trans (absorb_front a b)
      have vacant (h : b=none) : list (tail y) = [] := by
        have first : active xx 0 = false := by
          have val := congrArg Option.isSome h
          rw [←priorImage.2 0 rfl]
          exact (read_flag (fun j => y (0,j))).symm.trans val
        have noneLeft := no_rows xx (tail_compact x hc) first
        have nil : list y = [] := priorImage.1.trans ((congrArg coalesce noneLeft).trans rfl)
        rw [list_cons] at nil
        exact (List.append_eq_nil_iff.mp nil).2
      refine ⟨?_,?_⟩
      · change list z = _
        rw [list_cons z,list_cons (tail z),later,lh,rh,
          absorb_list a b (list (tail y)) vacant]
        rw [show b.toList ++ list (tail y) = list y from (list_cons y).symm,show list y = coalesce (list xx) from priorImage.1,list_cons x]
        cases aeq : read (fun j => x (0,j)) <;> simp [a,aeq,xx,coalesce]
      · intro i hi
        have eqn : i = 0 := Fin.ext hi
        exact eqn ▸ head

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentRuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical

/-- Consecutive nonempty fragments have the same label exactly when the latter starts at the
next source lane of the former, including two adjacent zero clamps. -/
theorem label_eq_iff (p q : Interval) (atNext : q.oldStart = p.oldStart+p.width) :
    label p = label q ↔ p.source.map (·+p.width) = q.source := by
  cases hp : p.source <;> cases hq : q.source <;> simp [label,hp,hq,atNext]
  omega

variable {old next : ℕ} (read : Fin old → Option (Fin next))

private theorem lane_label {p : Interval} (good : Good read p) (k : Fin old)
    (lo : p.oldStart ≤ k.val) (hi : k.val < p.oldStart+p.width) : OAI.Computability.BorderVNP.Packing.SewnField.slope read k.val = label p := by
  have h := good (k.val-p.oldStart) (by omega) k (Nat.add_sub_of_le lo).symm
  change (if h : k.val < old then (read ⟨k.val,h⟩).map (fun j => (j.val : ℤ)-k.val) else none) =
    p.source.map (fun j => (j : ℤ)-p.oldStart)
  rw [dite_eq_left k.isLt]
  cases a : read k <;> cases b : p.source <;> simp_all
  omega

private theorem ext_interval {p q : Interval} (a : p.oldStart=q.oldStart) (b : p.width=q.width)
    (c : p.source=q.source) : p=q := by
  cases p; cases q; simp_all

private theorem canon_suffix (runs : List Interval) (atLane : ℕ) (tiles : Partition old atLane runs)
    (positive : ∀ p ∈ runs, 0 < p.width) (good : ∀ p ∈ runs, Good read p)
    (separate : runs.IsChain (fun p q => label p ≠ label q))
    (first : atLane < old → OAI.Computability.BorderVNP.Packing.SewnField.start (OAI.Computability.BorderVNP.Packing.SewnField.slope read) atLane = atLane) :
    ((endsFrom read atLane).sort.map (OAI.Computability.BorderVNP.Packing.SewnField.interval read)) = runs := by
  induction runs generalizing atLane with
  | nil =>
    have h : endsFrom read atLane = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have low := (Finset.mem_filter.mp hk).2.1
      change atLane=old at tiles
      omega
    simp [h]
  | cons p tail ih =>
    obtain ⟨hp,cap,tiled⟩ := tiles
    subst atLane
    have pw := positive p List.mem_cons_self
    let f : Fin old := ⟨p.oldStart,by omega⟩
    let z : Fin old := ⟨p.oldStart+p.width-1,by omega⟩
    have zlo : p.oldStart ≤ z.val := by dsimp [z]; omega
    have zhi : z.val < p.oldStart+p.width := by dsimp [z]; omega
    have zend : z.val+1 = p.oldStart+p.width := by dsimp [z]; omega
    have gp := good p List.mem_cons_self
    have key (k : Fin old) (lo : p.oldStart ≤ k.val) (hi : k.val < p.oldStart+p.width) :
        OAI.Computability.BorderVNP.Packing.SewnField.runStart read k = f := by
      apply Fin.ext
      change OAI.Computability.BorderVNP.Packing.SewnField.start (OAI.Computability.BorderVNP.Packing.SewnField.slope read) k.val = p.oldStart
      apply (OAI.Computability.BorderVNP.Packing.SewnField.start_eq_of_constant (OAI.Computability.BorderVNP.Packing.SewnField.slope read) p.oldStart k.val lo ?_).trans (first f.isLt)
      intro j low high
      let u : Fin old := ⟨j,high.trans_lt k.isLt⟩
      exact (lane_label read gp u low (high.trans_lt hi)).trans
        (lane_label read gp f le_rfl (by dsimp [f]; omega)).symm
    have zk := key z zlo zhi
    have fresh (h : p.oldStart+p.width < old) : OAI.Computability.BorderVNP.Packing.SewnField.start (OAI.Computability.BorderVNP.Packing.SewnField.slope read) (p.oldStart+p.width) = p.oldStart+p.width := by
      cases tail with
      | nil => change p.oldStart+p.width = old at tiled; omega
      | cons q rs =>
        obtain ⟨atNext,qcap,_⟩ := tiled
        have qw := positive q (List.mem_cons_of_mem p List.mem_cons_self)
        have distinct := (List.isChain_cons_cons.mp separate).1
        let j : Fin old := ⟨p.oldStart+p.width,h⟩
        have right := lane_label read (good q (List.mem_cons_of_mem p List.mem_cons_self)) j
          (by change q.oldStart ≤ p.oldStart+p.width; omega)
          (by change p.oldStart+p.width < q.oldStart+q.width; omega)
        have different : OAI.Computability.BorderVNP.Packing.SewnField.slope read (z.val+1) ≠ OAI.Computability.BorderVNP.Packing.SewnField.slope read z.val := by
          rw [zend,show OAI.Computability.BorderVNP.Packing.SewnField.slope read (p.oldStart+p.width)=label q from right,lane_label read gp z zlo zhi]
          exact Ne.symm distinct
        rw [←zend,OAI.Computability.BorderVNP.Packing.SewnField.start,ite_eq_right different]
    have last (j : Fin old) (hj : OAI.Computability.BorderVNP.Packing.SewnField.runStart read j = OAI.Computability.BorderVNP.Packing.SewnField.runStart read z) : j ≤ z := by
      by_contra hn
      have large : p.oldStart+p.width ≤ j.val := by change ¬ j.val ≤ z.val at hn; omega
      have past := OAI.Computability.BorderVNP.Packing.SewnField.start_mono (OAI.Computability.BorderVNP.Packing.SewnField.slope read) large
      rw [fresh (large.trans_lt j.isLt)] at past
      have hkey : OAI.Computability.BorderVNP.Packing.SewnField.start (OAI.Computability.BorderVNP.Packing.SewnField.slope read) j.val = p.oldStart := congrArg Fin.val (hj.trans zk)
      omega
    have union : endsFrom read p.oldStart = insert z (endsFrom read (p.oldStart+p.width)) := by
      ext k
      simp only [endsFrom,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨low,atEnd⟩
        by_cases high : p.oldStart+p.width ≤ k.val
        · exact .inr ⟨high,atEnd⟩
        · have stop := atEnd z (zk.trans (key k low (by omega)).symm)
          exact .inl (Fin.ext (by change z.val ≤ k.val at stop; omega))
      · rintro (rfl|⟨high,atEnd⟩)
        · exact ⟨zlo,last⟩
        · exact ⟨by omega,atEnd⟩
    have sorted : (endsFrom read p.oldStart).sort = z :: (endsFrom read (p.oldStart+p.width)).sort := by
      rw [union]
      apply Finset.sort_insert
      · intro k hk
        exact zhi.le.trans (Finset.mem_filter.mp hk).2.1
      · intro hz
        exact Nat.not_le_of_lt zhi (Finset.mem_filter.mp hz).2.1
    have desc : OAI.Computability.BorderVNP.Packing.SewnField.interval read z = p := by
      have src := gp 0 pw f (by simp [f])
      rw [OAI.Computability.BorderVNP.Packing.SewnField.interval,zk]
      apply ext_interval
      · rfl
      · change z.val+1-p.oldStart = p.width; omega
      · cases H : p.source <;> simpa [H] using src
    rw [sorted,List.map_cons,desc]
    exact congrArg (p :: ·) (ih _ tiled (fun u hu => positive u (List.mem_cons_of_mem p hu))
      (fun u hu => good u (List.mem_cons_of_mem p hu)) separate.tail fresh)

/-- A positive chronological partition with different adjacent translations is exactly the
canonical ordered interval list of the actual lane map. Empty predecessors yield the empty list. -/
theorem canonical_of_partition (runs : List Interval) (tiles : Partition old 0 runs)
    (positive : ∀ p ∈ runs, 0 < p.width) (good : ∀ p ∈ runs, Good read p)
    (separate : runs.IsChain (fun p q => label p ≠ label q)) :
    runs = intervals read := by
  have e : endsFrom read 0 = Finset.univ.filter
      (fun k : Fin old => ∀ j : Fin old, OAI.Computability.BorderVNP.Packing.SewnField.runStart read j = OAI.Computability.BorderVNP.Packing.SewnField.runStart read k → j ≤ k) := by
    ext k; simp [endsFrom]
  rw [←canon_suffix read runs 0 tiles positive good separate (fun _ => rfl),e,intervals]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentNormalize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical

variable {old next : ℕ} (read : Fin old → Option (Fin next))

/-- Joining two continuing descriptors retains their entire partial lane map. -/
private theorem join_good {p q : Interval} (pg : Good read p) (qg : Good read q)
    (atNext : p.oldStart+p.width = q.oldStart) (src : p.source.map (·+p.width) = q.source) :
    Good read ⟨p.oldStart,p.width+q.width,p.source⟩ := by
  intro i hi k hval
  change i < p.width+q.width at hi
  change k.val = p.oldStart+i at hval
  by_cases pre : i < p.width
  · exact pg i pre k hval
  · have h := qg (i-p.width) (by omega) k (by omega)
    change (read k).map Fin.val = p.source.map (·+i)
    rw [←src] at h
    cases a : p.source <;> simp only [a,Option.map_none,Option.map_some] at h ⊢
    · exact h
    · exact h.trans (congrArg some (by omega))

private theorem prepend_maximal (p : Interval) (tail : List Interval)
    (room : p.oldStart+p.width ≤ old) (positive : 0 < p.width) (pg : Good read p)
    (h : Maximal read (p.oldStart+p.width) tail) :
    Maximal read p.oldStart (prependRun p tail) := by
  cases tail with
  | nil =>
    exact ⟨⟨rfl,room,h.tiles⟩,by simpa [prependRun] using positive,by simpa [prependRun] using pg,List.isChain_singleton _⟩
  | cons q qs =>
    obtain ⟨loc,qroom,tiled⟩ := h.tiles
    have qw := h.positive q List.mem_cons_self
    have qg := h.good q List.mem_cons_self
    by_cases comp : p.oldStart+p.width=q.oldStart ∧ p.source.map (·+p.width)=q.source
    · rw [prependRun,ite_eq_left comp]
      let r := (⟨p.oldStart,p.width+q.width,p.source⟩ : Interval)
      have endEq : r.oldStart+r.width = q.oldStart+q.width := by dsimp [r]; omega
      have rg := join_good read pg qg comp.1 comp.2
      have labelEq : label r = label q := (label_eq_iff p q loc).2 comp.2
      refine ⟨⟨rfl,endEq ▸ qroom,endEq ▸ tiled⟩,?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · change 0 < p.width+q.width; omega
        · exact h.positive z (List.mem_cons_of_mem q hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact rg
        · exact h.good z (List.mem_cons_of_mem q hz)
      · cases qs with
        | nil => exact List.isChain_singleton _
        | cons a rest =>
          have chain := List.isChain_cons_cons.mp h.separate
          exact List.isChain_cons_cons.mpr ⟨labelEq ▸ chain.1,chain.2⟩
    · rw [prependRun,ite_eq_right comp]
      refine ⟨⟨rfl,room,h.tiles⟩,?_,?_,List.isChain_cons_cons.mpr ⟨?_,h.separate⟩⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact positive
        · exact h.positive z hz
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact pg
        · exact h.good z hz
      · exact fun eqn => comp ⟨loc.symm,(label_eq_iff p q loc).mp eqn⟩

private theorem normalize_maximal (xs : List Interval) (k : ℕ) (tiles : Partition old k xs)
    (positive : ∀ p ∈ xs, 0<p.width) (good : ∀ p ∈ xs, Good read p) :
    Maximal read k (localRuns xs) := by
  induction xs generalizing k with
  | nil => exact ⟨tiles,by simp [localRuns],by simp [localRuns],List.isChain_nil⟩
  | cons p ps ih =>
    obtain ⟨loc,room,rest⟩ := tiles
    subst k
    exact prepend_maximal read p (localRuns ps) room (positive p List.mem_cons_self) (good p List.mem_cons_self)
      (ih _ rest (fun q hq => positive q (List.mem_cons_of_mem p hq)) (fun q hq => good q (List.mem_cons_of_mem p hq)))

/-- The site-local sparse merge returns exactly the canonical ordered zero and equality intervals. -/
theorem localRuns_eq (xs : List Interval) (tiles : Partition old 0 xs)
    (positive : ∀ p ∈ xs, 0 < p.width) (good : ∀ p ∈ xs, Good read p) :
    localRuns xs = intervals read := by
  have h := normalize_maximal read xs 0 tiles positive good
  exact canonical_of_partition read _ h.tiles h.positive h.good h.separate

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentProjection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

private theorem siteRuns_cons (v : ℕ) (a : Parsed) (L : List Parsed) :
    siteRuns v (a::L) = if a.site = v then a.run :: siteRuns v L else siteRuns v L := by
  by_cases h : a.site = v <;> simp [siteRuns,h]

private theorem siteRuns_empty (v : ℕ) (L : List Parsed) (absent : ∀ a ∈ L, a.site ≠ v) :
    siteRuns v L = [] := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [siteRuns_cons,ite_eq_right (absent a List.mem_cons_self)]
    exact ih fun b hb => absent b (List.mem_cons_of_mem a hb)

private theorem prepend_sites (a : Parsed) (L : List Parsed) :
    List.Sublist ((prepend a L).map Parsed.site) (a.site :: L.map Parsed.site) := by
  cases L with
  | nil => simp [prepend]
  | cons b L =>
    by_cases h : a.compatible b
    · simp only [prepend,ite_eq_left h,List.map_cons,Parsed.join]
      exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))
    · simp [prepend,h]

private theorem coalesce_sites (L : List Parsed) :
    List.Sublist ((coalesce L).map Parsed.site) (L.map Parsed.site) := by
  induction L with
  | nil => exact List.Sublist.refl _
  | cons a L ih => exact (prepend_sites a (coalesce L)).trans (ih.cons_cons a.site)

private theorem project_prepend (v : ℕ) (a : Parsed) (L : List Parsed)
    (sorted : (a::L).Pairwise (fun x y => x.site ≤ y.site)) :
    siteRuns v (prepend a L) =
      if a.site = v then prependRun a.run (siteRuns v L) else siteRuns v L := by
  cases L with
  | nil =>
    by_cases ha : a.site = v <;> simp [siteRuns,prepend,prependRun,ha]
  | cons b L =>
    by_cases ha : a.site = v
    · by_cases hb : b.site = v
      · by_cases h : a.run.oldStart+a.run.width = b.run.oldStart ∧ a.run.source.map (·+a.run.width) = b.run.source
        · have hc : a.compatible b := ⟨ha.trans hb.symm,h⟩
          simp [prepend,hc,siteRuns_cons,Parsed.join,ha,hb,prependRun,h]
        · have hc : ¬ a.compatible b := fun hab => h hab.2
          simp [prepend,hc,siteRuns_cons,ha,hb,prependRun,h]
      · have ab : a.site ≠ b.site := fun eq => hb (eq.symm.trans ha)
        have hc : ¬ a.compatible b := fun h => ab h.1
        have lt : v < b.site := lt_of_le_of_ne (ha ▸ (List.pairwise_cons.mp sorted).1 b List.mem_cons_self) (Ne.symm hb)
        have absent : siteRuns v (b::L) = [] := by
          apply siteRuns_empty
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact (lt.trans_le ((List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 x hx)).ne'
        rw [prepend,ite_eq_right hc,siteRuns_cons,ite_eq_left ha,absent,ite_eq_left ha,prependRun]
    · by_cases hc : a.compatible b
      · have hb : b.site ≠ v := fun eq => ha (hc.1.trans eq)
        simp [prepend,hc,siteRuns_cons,Parsed.join,ha,hb]
      · simp [prepend,hc,siteRuns_cons,ha]

/-- Projecting the coalesced owner-sorted stream gives the independently
coalesced interval list of each owner. -/
theorem project_coalesce (v : ℕ) (L : List Parsed)
    (sorted : L.Pairwise (fun a b => a.site ≤ b.site)) :
    siteRuns v (coalesce L) = localRuns (siteRuns v L) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hs : (a :: coalesce L).Pairwise (fun x y => x.site ≤ y.site) := by
      apply (List.pairwise_map (R := (· ≤ ·))).mp
      exact (List.pairwise_map.mpr sorted).sublist ((coalesce_sites L).cons_cons a.site)
    change siteRuns v (prepend a (coalesce L)) = _
    rw [project_prepend v a _ hs,ih (List.pairwise_cons.mp sorted).2,siteRuns_cons]
    by_cases ha : a.site = v <;> simp [ha,localRuns]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort ParseBatchCounts PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

private theorem norm_values (x : Pin n w → Bool) (i : Fin n) :
    let z := (normalize n w).eval x
    (active z i = true ↔ active x i = true ∧ 0 < (parse x i).run.width) ∧
      (∀ c : Column w, c ≠ .inl false → z (i,c) = x (i,c)) ∧ parse z i = parse x i := by
  intro z
  have init : (Frame.initial (id : Pin n w → _)).eval x = x := funext fun c => Frame.initial_eval id x c
  have field (c : Column w) (h : c ≠ .inl false) : z (i,c) = x (i,c) := by
    cases c with
    | inl b => cases b <;> simp_all [z,normalize,normBit,StatementCircuit.Expr.eval]
    | inr a => simp [z,normalize,normBit,init,StatementCircuit.Expr.eval]
  refine ⟨?_,field,?_⟩
  · have test := OAI.Computability.BorderVNP.ParseRecords.eqWord_eval (widthWord (w := w) i) (fun _ => .const false) x
    change _ ↔ (parse x i).run.width = value (fun _ : Fin w => false) at test
    rw [OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value] at test
    simp only [active,z,normalize,Frame.step_eval,normBit,enable,init,StatementCircuit.Expr.eval,
      Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Nat.pos_iff_ne_zero]
    exact and_congr_right fun _ => not_congr test
  · simp [parse,parseRow,word,field]

private theorem encoded (x : Pin n w → Bool) (i : Fin (2^level n)) :
    let a := rowAt ((normalize n w).eval x) i
    (fun j => (loaded n w).eval x (i,j)) =
      ParseBatchLookup.prepend (keyBits (decide (n ≤ i.val)) (!a (.inl false))
        (fun j => a (.inr (0,j))) (fun j => a (.inr (1,j)))) (a ∘ (Fintype.equivFin (Column w)).symm) := by
  intro a
  let z := (normalize n w).eval x
  let ev (e : Expr (Pin n w)) := e.eval z
  have hr (c : Column w) : ev (raw i c) = a c := by
    by_cases h : i.val < n <;> simp [ev,raw,a,rowAt,z,h,StatementCircuit.Expr.eval]
  simp only [loaded,Frame.step_eval]
  change (ev ∘ encode i) = _
  unfold encode keyBits
  rw [prepend_map,Fin.comp_cons,Fin.comp_cons,prepend_map]
  have hd : ev (.not (raw i (.inl false))) = !a (.inl false) := congrArg Bool.not (hr _)
  simp only [Function.comp_def,hr,hd]
  rfl

private theorem head_le {m : ℕ} {a b : Bool} {s t : Fin m → Bool}
    (h : value (Fin.cons a s) ≤ value (Fin.cons b t)) : a.toNat ≤ b.toNat := by
  have ht := value_lt (fun i => t i)
  cases a <;> cases b <;> simp_all [value]
  omega

private theorem strip_head {m : ℕ} {a : Bool} {s t : Fin m → Bool}
    (h : value (Fin.cons a s) ≤ value (Fin.cons a t)) : value s ≤ value t := by
  simpa only [value,Fin.cons_zero,Fin.cons_succ,Nat.add_le_add_iff_left] using h

private theorem restrict_positions {N m : ℕ} (fit : m ≤ N) (π : Equiv.Perm (Fin N))
    (initial : ∀ i j : Fin N, i ≤ j → (π j).val < m → (π i).val < m) :
    ∀ i, (π i).val < m ↔ i.val < m := by
  intro i
  constructor
  · intro h
    let f (k : Fin (i.val+1)) : Fin m := ⟨(π ⟨k.val,by have := k.isLt; have := i.isLt; omega⟩).val,
      initial _ i (by change k.val ≤ i.val; omega) h⟩
    have inj : Function.Injective f := by
      intro a b eq
      have e : π (a.castLE (Nat.succ_le_of_lt i.isLt)) = π (b.castLE (Nat.succ_le_of_lt i.isLt)) :=
        Fin.ext (congrArg (@Fin.val m) eq)
      exact Fin.castLE_injective _ (π.injective e)
    have card := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at card
    omega
  · intro hi
    by_contra h
    have small (k : Fin m) : (π.symm (k.castLE fit)).val < i.val := by
      by_contra! hh
      apply h
      exact initial i (π.symm (k.castLE fit)) hh (by simp)
    let f (k : Fin m) : Fin i.val := ⟨_,small k⟩
    have inj : Function.Injective f := by
      intro a b eq
      have e : π.symm (a.castLE fit) = π.symm (b.castLE fit) := Fin.ext (congrArg (@Fin.val i.val) eq)
      exact Fin.castLE_injective _ (π.symm.injective e)
    have card := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at card
    omega

private theorem sorted_rows (x : Pin n w → Bool) :
    let z := (normalize n w).eval x
    let y := (sortedFrame n w).eval x
    ∃ π : Equiv.Perm (Fin n), (∀ i c, y (i,c) = z (π i,c)) ∧
      Monotone (fun i : Fin n => value (Fin.cons (!active y i) (ParseBatchLookup.prepend
        (fun j => y (i,.inr (0,j))) (fun j => y (i,.inr (1,j)))))) := by
  intro z y
  let f := loaded n w
  obtain ⟨ρ,rows⟩ := phases_order f x
  let a (i : Fin (2^level n)) := rowAt z (ρ i)
  let key (i : Fin (2^level n)) := keyBits (decide (n ≤ (ρ i).val)) (!(a i (.inl false)))
    (fun j => a i (.inr (0,j))) (fun j => a i (.inr (1,j)))
  have wordAt (i : Fin (2^level n)) :
      (fun j => (phases (level n) le_rfl f).eval x (i,j)) =
        ParseBatchLookup.prepend (key i) (a i ∘ (Fintype.equivFin (Column w)).symm) :=
    (funext (rows i)).trans (encoded x (ρ i))
  have keys : Monotone (fun i => value (key i)) := by
    intro i j hij
    have h := phases_monotone f x hij
    change value _ ≤ value _ at h
    rw [wordAt,wordAt] at h
    simpa only [ordinal_of_return] using (Nat.div_le_div_right (c := 2^bits w) h)
  have fit := Nat.le_pow_clog (by decide : 1 < 2) n
  have bounds := restrict_positions fit ρ (by
    intro i j hij hj
    have h := head_le (keys hij)
    by_contra! hi
    simp only [hi,decide_true,Bool.toNat_true,not_le_of_gt hj,decide_false,Bool.toNat_false] at h
    omega)
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(ρ (index i)).val,(bounds _).2 i.isLt⟩
      invFun := fun i => ⟨(ρ.symm (index i)).val,(bounds _).1 (by rw [ρ.apply_symm_apply]; exact i.isLt)⟩
      left_inv := fun i => by apply Fin.ext; change (ρ.symm (ρ (index i))).val = i.val; simp [index]
      right_inv := fun i => by apply Fin.ext; change (ρ (ρ.symm (index i))).val = i.val; simp [index] }
  have real (i : Fin n) : (ρ (index i)).val < n := (bounds _).2 i.isLt
  have a_real (i : Fin n) (c) : a (index i) c = z (π i,c) := by simp only [a,rowAt,real,dite_true]; rfl
  have copy (i : Fin n) (c) : y (i,c) = z (π i,c) := by
    simp only [y,sortedFrame,Frame.select_eval]
    have h := congrFun (wordAt (index i)) (ParseBatchLookup.lowPin (rankBits w) (Fintype.equivFin _ c))
    simpa only [prepend_low,Function.comp_apply,Equiv.symm_apply_apply,a_real,f] using h
  refine ⟨π,copy,?_⟩
  intro i j hij
  have h := keys (show index i ≤ index j from hij)
  simp only [key,keyBits,not_le_of_gt (real _),decide_false,a_real] at h
  simp only [active,copy]
  exact strip_head h

private theorem prefix_count {α : Type*} (p : Fin n → Bool) (f : Fin n → α)
    (closed : ∀ i j, i ≤ j → p j = true → p i = true) (i : Fin n) :
    p i = true ↔ i.val < ((List.finRange n).filterMap (fun j => if p j then some (f j) else none)).length := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    by_cases h : p 0 = true
    · rw [List.finRange_succ,List.filterMap_cons]
      simp only [h,ite_true,List.filterMap_map,List.length_cons]
      refine Fin.cases (by simpa only [Fin.val_zero,h,true_iff] using Nat.succ_pos _) (fun k => ?_) i
      exact (ih (fun j => p j.succ) (fun j => f j.succ) (fun a b ab => closed _ _ (Fin.succ_le_succ_iff.mpr ab)) k).trans
        Nat.succ_lt_succ_iff.symm
    · have hn (j : Fin (m+1)) : p j ≠ true := fun hj => h (closed 0 j (Fin.zero_le j) hj)
      have hempty : (List.finRange (m+1)).filterMap (fun j => if p j then some (f j) else none) = [] :=
        List.filterMap_eq_nil_iff.mpr (fun j _ => by simp [hn j])
      rw [hempty]
      simp [hn i]

/-- Actual Batcher sorting gives the positive enabled fragments in lexicographic order,
followed by the disabled tail, for every physical input and every word width. -/
theorem sortedFrame_values (x : Pin n w → Bool) : Sorted x ((sortedFrame n w).eval x) := by
  let z := (normalize n w).eval x
  let y := (sortedFrame n w).eval x
  change Sorted x y
  obtain ⟨π,copy,mono⟩ := sorted_rows x
  have act (i : Fin n) : active y i = true ↔ active x (π i) = true ∧ 0 < (parse x (π i)).run.width := by
    have he : active y i = active z (π i) := copy i _
    rw [he]
    exact (norm_values x (π i)).1
  have parsed (i : Fin n) : parse y i = parse x (π i) := by
    have he : parse y i = parse z (π i) := congrArg parseRow (funext (copy i))
    exact he.trans (norm_values x (π i)).2.2
  have closed (i j : Fin n) (hij : i ≤ j) (hj : active y j = true) : active y i = true := by
    have h := head_le (mono hij)
    change (!active y i).toNat ≤ (!active y j).toNat at h
    cases hi : active y i with
    | false => simp [hi,hj] at h
    | true => rfl
  refine ⟨⟨π,fun i => ⟨act i,fun c hc => (copy i c).trans ((norm_values x (π i)).2.1 c hc),parsed i⟩⟩,?_,
    prefix_count (active y) (parse y) closed,?_⟩
  · let source (i : Fin n) := (if active x i then some (parse x i) else none).filter (fun p => decide (0<p.run.width))
    have hv (i : Fin n) : (if active y i then some (parse y i) else none) = source (π i) := by
      by_cases ha : active x (π i) = true <;> by_cases hp : 0 < (parse x (π i)).run.width <;>
        simp [source,act,ha,hp,parsed,Option.filter]
    have perm := π.map_finRange_perm.filterMap source
    simpa only [list,List.filter_filterMap,hv,source,List.filterMap_map,Function.comp_def] using perm
  · apply List.pairwise_filterMap.mpr
    apply (List.pairwise_lt_finRange n).imp
    intro i j hij u hu v hv
    by_cases hi : active y i = true
    · by_cases hj : active y j = true
      · simp only [hi,hj,ite_true,Option.some.injEq] at hu hv
        subst u; subst v
        have h := mono hij.le
        change value (Fin.cons (!active y i) _) ≤ value (Fin.cons (!active y j) _) at h
        simp only [hi,hj,Bool.not_true] at h
        have ht := strip_head h
        have site := Nat.div_le_div_right (c := 2^w) ht
        simp only [ordinal_of_return] at site
        change (parse y i).site ≤ (parse y j).site at site
        rcases site.lt_or_eq with lt | eq
        · exact Or.inl lt
        · refine Or.inr ⟨eq,?_⟩
          simp only [ParseBatchLookup.value_prepend] at ht
          change (parse y i).site*2^w + (parse y i).run.oldStart ≤
            (parse y j).site*2^w + (parse y j).run.oldStart at ht
          rw [eq] at ht
          exact Nat.le_of_add_le_add_left ht
      · simp [hj] at hv
    · simp [hi] at hu

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

/-- Source order at one site after the splice, including the row boundaries. -/
theorem Schema.append_at (x : Pins R B d → Bool) (y : Pins R' B' d → Bool) (key : ℕ) :
    (S.append T).atSite (Sum.elim x y ∘ appendPin) key = S.atSite x key ++ T.atSite y key := by
  simp only [Schema.append,Schema.atSite,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Schema.read,owner,appendPin,Sum.elim_inl,Sum.elim_inr]
  rfl

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentPair
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open PairGate

variable {w : ℕ}

private theorem saved (x : Raw w → Bool) (p : Raw w) : (PairGate.loaded w).eval x (.inl p) = x p := by
  simp [PairGate.loaded,loadBit,StatementCircuit.Expr.eval]

private theorem identity_of_false (x : Raw w → Bool) (hm : merge.eval ((PairGate.loaded w).eval x) = false) :
    (pair w).eval x = x := by
  funext ⟨b,c⟩
  cases b <;> rcases c with f | ⟨k,j⟩
  · cases f <;> simp [pair,outputBit,StatementCircuit.Expr.eval,saved]
  · by_cases h : k = 2 <;> simp [pair,outputBit,h,mux_eval,hm,rawWord,StatementCircuit.Expr.eval,saved]
  · cases f <;> simp [pair,outputBit,flag,hm,StatementCircuit.Expr.eval,saved]
  · simp [pair,outputBit,StatementCircuit.Expr.eval,saved]

private theorem joined_width (x : Raw w → Bool) (hm : merge.eval ((PairGate.loaded w).eval x) = true)
    (fits : word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 < 2^w) :
    word (fun j => (pair w).eval x (false,j)) 2 =
      word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 := by
  have hs := sum_value x (1 : Fin 3) (by simpa using fits)
  simp only [decide_true] at hs
  simp only [word,pair,Frame.step_eval,outputBit,ite_true,mux_eval,hm]
  exact hs

private theorem identity_absorb {l r : Column w → Bool}
    (h : ¬ (l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r))) :
    absorb (read l) (read r) = (read l,read r) := by
  cases hl : l (.inl false) <;> cases hr : r (.inl false) <;> simp_all [absorb,read]

/-- For every pair of in-bounds enabled descriptors, the circuit returns the exact
joined interval in its left slot and clears its right slot precisely when the two
partial translations continue. -/
theorem pair_spec (w : ℕ) : PairSpec (pair w) := by
  intro x fits
  let l : Column w → Bool := fun j => x (false,j)
  let r : Column w → Bool := fun j => x (true,j)
  let z := (pair w).eval x
  change (read (fun j => z (false,j)),read (fun j => z (true,j))) = absorb (read l) (read r)
  have test := merge_iff x fits
  change _ ↔ l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r) at test
  cases hm : merge.eval ((PairGate.loaded w).eval x) with
  | false =>
    have neg := mt test.mpr (by simp [hm])
    have h := identity_of_false x hm
    change z = x at h
    rw [h]
    exact (identity_absorb neg).symm
  | true =>
    obtain ⟨hl,hr,hc⟩ := test.mp hm
    have hb := fits true (parseRow r) (by change parseRow r ∈ read r; simp [read,hr])
    have hw := (Parsed.join_fits hc hb).1
    change word l 1 + (word l 2 + word r 2) < 2^w at hw
    have width := joined_width x hm (by change word l 2 + word r 2 < _; omega)
    have field (k : Fin 4) (h : k ≠ 2) : word (fun j => z (false,j)) k = word l k := by
      simp [z,pair,word,outputBit,h,rawWord,StatementCircuit.Expr.eval,saved,l]
    have enabled (t : Bool) : z (false,.inl t) = l (.inl t) := by
      cases t <;> simp [z,pair,outputBit,StatementCircuit.Expr.eval,saved,l]
    have disabled : z (true,.inl false) = false := by
      simp [z,pair,outputBit,hm,StatementCircuit.Expr.eval]
    change word (fun j => z (false,j)) 2 = word l 2 + word r 2 at width
    simp only [read,enabled,disabled,hl,hr,ite_true,Bool.false_eq_true,ite_false,absorb,hc]
    simp only [parseRow,Parsed.join,enabled,field 0 (by decide),field 1 (by decide),field 3 (by decide),width]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentSortPartition
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

variable {n w old next k : ℕ}

private theorem positive_projection (v : ℕ) (xs : List Parsed) :
    siteRuns v (xs.filter (fun p => decide (0 < p.run.width))) =
      (siteRuns v xs).filter (fun r => decide (0 < r.width)) := by
  unfold siteRuns
  rw [List.filterMap_filter,List.filter_filterMap]
  apply congrArg (fun f => xs.filterMap f)
  funext p
  by_cases hs : p.site = v <;> by_cases hp : 0 < p.run.width <;> simp [hs,hp,Option.filter]

/-- Sorted input fragments are ordered by owner and by predecessor offset within each owner. -/
theorem Sorted.siteOrder {x y : Pin n w → Bool} (h : Sorted x y) :
    (list y).Pairwise (fun a b => a.site ≤ b.site) :=
  h.ordered.imp (by intro a b hab; unfold Parsed.before at hab; omega)

private theorem projected_order {xs : List Parsed} (h : xs.Pairwise Parsed.before) (v : ℕ) :
    (siteRuns v xs).Pairwise (fun a b => a.oldStart ≤ b.oldStart) := by
  apply List.pairwise_filterMap.mpr
  apply h.imp
  intro a b hab r hr s hs
  by_cases ha : a.site = v
  · by_cases hb : b.site = v
    · simp only [ha,hb,ite_true,Option.some.injEq] at hr hs
      subst r; subst s
      unfold Parsed.before at hab
      omega
    · simp [hb] at hs
  · simp [ha] at hr

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentSortCover
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

variable {n w old k : ℕ}

private theorem count_one {xs : List Interval} {j : ℕ}
    (one : ∃! i : Fin xs.length, (xs.get i).oldStart ≤ j ∧ j < (xs.get i).oldStart+(xs.get i).width) :
    xs.countP (hit j) = 1 := by
  obtain ⟨i,hi,only⟩ := one
  have e : hit j ∘ xs.get = fun a => decide (a = i) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,hit,decide_eq_true_eq]
    exact ⟨fun ha => only a ha, fun eq => eq ▸ hi⟩
  calc
    xs.countP (hit j) = ((List.finRange xs.length).map xs.get).countP (hit j) := by rw [List.map_get_finRange]
    _ = ((List.finRange xs.length).filter (fun a => decide (a=i))).length := by
      rw [List.countP_map,e,List.countP_eq_length_filter]
    _ = 1 := by simp [List.filter_eq]

private theorem partition_of_counts (xs : List Interval) (cap : k ≤ old)
    (bounds : ∀ p ∈ xs, k ≤ p.oldStart ∧ p.oldStart+p.width ≤ old)
    (pos : ∀ p ∈ xs, 0 < p.width) (order : xs.Pairwise (fun a b => a.oldStart ≤ b.oldStart))
    (one : ∀ j, k ≤ j → j < old → xs.countP (hit j) = 1) : Partition old k xs := by
  induction xs generalizing k with
  | nil =>
    change k = old
    by_contra! hn
    have h := one k le_rfl (lt_of_le_of_ne cap hn)
    simp at h
  | cons a xs ih =>
    have ⟨alo,ahi⟩ := bounds a List.mem_cons_self
    have aw := pos a List.mem_cons_self
    have hp (p) (mem : p ∈ xs) := pos p (List.mem_cons_of_mem _ mem)
    have hbound (p) (mem : p ∈ xs) := bounds p (List.mem_cons_of_mem _ mem)
    have minKey := (List.pairwise_cons.mp order).1
    have atStart : a.oldStart = k := by
      have hc := one k le_rfl (by omega)
      have nonempty : 0 < (a::xs).countP (hit k) := by omega
      obtain ⟨p,mem,contains⟩ := List.countP_pos_iff.mp nonempty
      have bound := (of_decide_eq_true contains : p.oldStart ≤ k ∧ k < p.oldStart+p.width).1
      rcases List.mem_cons.mp mem with rfl|mem
      · omega
      · exact le_antisymm ((minKey p mem).trans bound) alo
    refine ⟨atStart,ahi,ih ahi ?_ hp (List.pairwise_cons.mp order).2 ?_⟩
    · intro p mem
      refine ⟨?_,(hbound p mem).2⟩
      by_contra! overlaps
      have hmin := minKey p mem
      have pw := hp p mem
      have hc := one p.oldStart (hbound p mem).1 (by have := (hbound p mem).2; omega)
      have aHit : hit p.oldStart a = true := decide_eq_true ⟨hmin,overlaps⟩
      have pHit : hit p.oldStart p = true := decide_eq_true ⟨le_rfl,by omega⟩
      have ht := List.countP_pos_iff.mpr ⟨p,mem,pHit⟩
      rw [List.countP_cons_of_pos aHit] at hc
      omega
    · intro j lo hi
      have hc := one j (by omega) hi
      exact (List.countP_cons_of_neg (p := hit j) (a := a) (l := xs) (by simp [hit,not_lt_of_ge lo])).symm.trans hc

/-- The owner's physical rows form a complete consecutive partition after sorting as soon
as the raw rows are in bounds and each old lane has one covering row occurrence. -/
theorem Sorted.sitePartition_of_cover {x y : Pin n w → Bool} (h : Sorted x y) (v old : ℕ)
    (fit : ∀ p ∈ siteRuns v (list x), p.oldStart+p.width ≤ old)
    (one : UniqueCover old (siteRuns v (list x))) : Partition old 0 (siteRuns v (list y)) := by
  let raw := siteRuns v (list x)
  let keep := fun p : Interval => decide (0<p.width)
  have perm : (siteRuns v (list y)).Perm (raw.filter keep) := by
    have m := h.perm.filterMap (fun p => if p.site=v then some p.run else none)
    change (siteRuns v (list y)).Perm (siteRuns v _) at m
    simpa only [positive_projection] using m
  apply partition_of_counts _ (Nat.zero_le _)
    (fun p mem => ⟨Nat.zero_le _,fit p (List.mem_filter.mp (perm.subset mem)).1⟩)
    (fun p mem => of_decide_eq_true (List.mem_filter.mp (perm.subset mem)).2) (projected_order h.ordered v)
  intro j _ hj
  have counts := perm.countP_eq (hit j)
  rw [List.countP_filter] at counts
  have keepHit : (fun p => hit j p && keep p) = hit j := by
    funext p
    by_cases h : p.oldStart ≤ j ∧ j < p.oldStart+p.width
    · have hw : 0 < p.width := by omega
      simp [hit,keep,h,hw]
    · simp [hit,h]
  rw [keepHit] at counts
  exact counts.trans (count_one (one ⟨j,hj⟩))

/-- At an authentically covered owner, coalescing the live sorted fragments computes
the canonical intervals of the full predecessor-to-source map. -/
theorem Sorted.coalesced_siteRuns_of_cover {x y : Pin n w → Bool} (h : Sorted x y) (v : ℕ)
    {next : ℕ} (read : Fin old → Option (Fin next)) (fit : ∀ p ∈ siteRuns v (list x), p.oldStart+p.width ≤ old)
    (one : UniqueCover old (siteRuns v (list x))) (good : ∀ p ∈ siteRuns v (list x), Good read p) :
    siteRuns v (coalesce (list y)) = intervals read := by
  have m := h.perm.filterMap (fun p => if p.site=v then some p.run else none)
  change (siteRuns v (list y)).Perm (siteRuns v _) at m
  rw [positive_projection] at m
  rw [project_coalesce _ _ h.siteOrder]
  exact localRuns_eq read _ (h.sitePartition_of_cover v old fit one)
    (fun p hp => of_decide_eq_true (List.mem_filter.mp (m.subset hp)).2)
    (fun p hp => good p (List.mem_filter.mp (m.subset hp)).1)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentMaximal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {n w old next : ℕ}

/-- The physical output has exactly the sparse, chronologically coalesced list. -/
theorem maximal_list (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) :
    list ((maximal n w).eval x) = coalesce (list ((sortedFrame n w).eval x)) := by
  let y := (sortedFrame n w).eval x
  have correct := sortedFrame_values x
  have compact : Compact y := fun i j hij live => (correct.compact i).mpr (Nat.lt_of_le_of_lt hij ((correct.compact j).mp live))
  have hfit (a) (ha : a ∈ list y) := List.mem_filter.mp (correct.perm.subset ha)
  have allFit (a) (ha : a ∈ list y) := fit a (hfit a ha).1 (of_decide_eq_true (hfit a ha).2)
  have output : (maximal n w).eval x = (canonical n w).eval ((scan (pair w) n).eval y) := by
    funext i
    simp [maximal,Frame.subst_eval,y]
  rw [output,canonical_list]
  exact (scan_state _ (pair_spec w) n y compact allFit).1

/-- The true input may be supplied solely as an unordered, uniquely covering physical
roster. No predecessor bit is an input pin to the coalescing circuit. -/
theorem maximal_siteRuns_of_cover (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w)
    (v : ℕ) (read : Fin old → Option (Fin next)) (cover : Covers (siteRuns v (list x)) read)
    (one : UniqueCover old (siteRuns v (list x))) :
    siteRuns v (list ((maximal n w).eval x)) = intervals read := by
  rw [maximal_list x fit]
  exact (sortedFrame_values x).coalesced_siteRuns_of_cover v read cover.oldFit one
    (fun p hp j hj k hk => cover.agrees p hp j hj k hk)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeSections
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B R' B' σ V : Type*} {d : ℕ} (S : Schema R B) (T : Schema R' B')

/-- A complete initial or retained public site tape is already a physical section. -/
theorem Schema.Image.toSection {x : Pins R B d → Bool} {id : V ↪ ℕ} {sites : V → Site}
    (h : S.Image x id sites) : S.Section x id (fun v => (sites v).rows) := ⟨h.owners,h.records⟩

/-- When the section's row list is the actual installed private program's directory,
the same public pins certify the complete tape at this node. -/
theorem Schema.Section.image {x : Pins R B d → Bool} {id : V ↪ ℕ} {rows : V → List Record}
    (h : S.Section x id rows) (sites : V → Site) (records : ∀ v, rows v = (sites v).rows) :
    S.Image x id sites := ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked) (records v))⟩

/-- Chronological appends preserve both exact row lists and absence of active phantom owners. -/
theorem Schema.Section.append {x : Pins R B d → Bool} {y : Pins R' B' d → Bool} {id : V ↪ ℕ}
    {rows cols : V → List Record} (hx : S.Section x id rows) (hy : T.Section y id cols) :
    (S.append T).Section (Sum.elim x y ∘ appendPin) id (fun v => rows v ++ cols v) := by
  constructor
  · rintro (r|r) hr ha
    · have present : r ∈ S.rows := by simpa [Schema.append] using hr
      exact hx.owners r present ha
    · have present : r ∈ T.rows := by simpa [Schema.append] using hr
      exact hy.owners r present ha
  · intro v
    rw [S.append_at,hx.atSite,hy.atSite,List.map_append]

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- The actual Boolean append instruction realizes the concatenation of its two
verified source sections on exactly the same input assignment. -/
theorem appendFrame_section (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) (x : σ → Bool)
    (id : V ↪ ℕ) (rows cols : V → List Record) (hf : S.Section (f.eval x) id rows) (hg : T.Section (g.eval x) id cols) :
    (S.append T).Section ((appendFrame f g).eval x) id (fun v => rows v ++ cols v) := by
  have eval : (appendFrame f g).eval x = Sum.elim (f.eval x) (g.eval x) ∘ appendPin := by
    funext z
    rcases z with ⟨(r|r),j⟩ | (b|b) <;> simp [appendFrame,appendPin]
  rw [eval]
  exact hf.append _ _ hg

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordEmitter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse

open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

private theorem eval_expr (x : Input n w → Bool) (r) : (frame n w).eval x r = (expr r).eval x := by
  have hid : (Frame.initial (id : Input n w → _)).eval x = x := funext (Frame.initial_eval id x)
  simp only [frame,Frame.step_eval,hid]

/-- The active slot has exactly the observed opcode. -/
theorem flag (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    (frame n w).eval x (.inl ((i,b),.inl ())) = true ↔
      Fragment.active (x ∘ Sum.inl) i = true ∧ x (.inl (i,.inl true)) = b := by
  cases b <;> simp [eval_expr,expr,Fragment.active,StatementCircuit.Expr.eval]

/-- Both fixed opcode candidates carry the same actual physical site number. -/
theorem owner_eq (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    owner ((frame n w).eval x) (i,b) = (Fragment.parse (x ∘ Sum.inl) i).site := by
  simp [owner,eval_expr,expr,raw,Fragment.parse,Fragment.parseRow,Fragment.word,StatementCircuit.Expr.eval]

private theorem lit_value (x : Input n w → Bool) (a : ℕ) (h : a < 2^w) : wordValue x (lit a) = a :=
  (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt h)

private theorem plus_value (x : Input n w → Bool) (i : Fin n) (b : Bool) (k : Fin 4)
    (fit : baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k < 2^w) :
    wordValue x (plus i b k) = baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k :=
  addWord_value _ _ _ fit

private theorem scalar_values (x : Input n w → Bool) (i : Fin n) (s : Site)
    (hw : baseWord x i false = s.work) (he : baseWord x i true = s.size)
    (one : 1 < 2^w) (oldFit : s.work + Fragment.word (fun j => x (.inl (i,j))) 1 < 2^w)
    (newFit : x (.inl (i,.inl true)) = true → s.size + Fragment.word (fun j => x (.inl (i,j))) 3 < 2^w)
    (c : Fin 9) (valid : c.val < count (x (.inl (i,.inl true)))) :
    let z := Fragment.word fun j => x (.inl (i,j))
    value (fun j => (frame n w).eval x (.inr (i,c,j))) =
      ![Bool.toNat (x (.inl (i,.inl true))),1,z 2,s.work+z 1,0,1,s.size+z 3,0,1] c := by
  intro z
  simp only [eval_expr,expr]
  have old := plus_value x i false 1 (by rwa [hw])
  rw [hw] at old
  have h0 := lit_value x 0 (Nat.two_pow_pos _)
  have h1 := lit_value x 1 one
  have op : wordValue x (fun j => scalar i 0 j) = (x (.inl (i,.inl true))).toNat := by
    cases h : x (.inl (i,.inl true)) with
    | false => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.false_and,Bool.toNat_false] using (OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w)
    | true => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.true_and,Bool.toNat_true] using h1
  cases hs : x (.inl (i,.inl true)) with
  | false =>
    have hk : c.val < 6 := by simpa [hs,count] using valid
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | rfl | (exfalso; exact (by decide : ¬ (6:ℕ) < 6) hk)
  | true =>
    have new := plus_value x i true 3 (by rw [he]; exact newFit hs)
    rw [he] at new
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | exact new | rfl

private theorem canonical (b : Bool) (s : Site) (start wid new : ℕ) :
    List.ofFn (fun k : Fin (count b) =>
      (Layer.kind (k.castLE (count_le b)),![b.toNat,1,wid,s.work+start,0,1,s.size+new,0,1] (k.castLE (count_le b)))) =
      marked (Interval.record s ⟨start,wid,if b then some new else none⟩) := by cases b <;> rfl

/-- The immutable six or nine words and both address relocation positions describe the
actual selected interval of the retained site's input. Only a live source needs a fitting target. -/
theorem read (x : Input n w → Bool) (i : Fin n) (s : Site) (one : 1 < 2^w)
    (hw : value (fun j => x (.inr (i,false,j))) = s.work)
    (he : value (fun j => x (.inr (i,true,j))) = s.size)
    (oldFit : s.work + (Fragment.parse (x ∘ Sum.inl) i).run.oldStart < 2^w)
    (newFit : ∀ j ∈ (Fragment.parse (x ∘ Sum.inl) i).run.source, s.size+j < 2^w) :
    (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
      marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s) := by
  let b := x (.inl (i,.inl true))
  let z := Fragment.word (fun j => x (.inl (i,j)))
  have target : b = true → s.size + z 3 < 2^w := by
    intro h
    apply newFit
    change z 3 ∈ (if b then some (z 3) else none)
    simp [h]
  change _ = marked (Interval.record s ⟨z 1,z 2,if b then some (z 3) else none⟩)
  rw [← canonical b s,Schema.read]
  apply List.ext_getElem
  · simp [schema,tags,b]
  · intro j hj hj'
    simp only [schema,List.getElem_ofFn,tags] at *
    have hlt : j < count b := by simpa using hj'
    let c : Fin 9 := ⟨j,hlt.trans_le (count_le b)⟩
    apply Prod.ext
    · change (List.ofFn _)[j]' _ = _
      rw [List.getElem_ofFn]
    · exact scalar_values x i s hw he one oldFit target c hlt

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordSection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse
open scoped Classical

variable {n w : ℕ} {V : Type*}

private theorem mem_run (x : Input n w → Bool) (key : ℕ) (i : Fin n)
    (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = key) :
    (Fragment.parse (x ∘ Sum.inl) i).run ∈ runsAt (Fragment.list (x ∘ Sum.inl)) key := by
  refine List.mem_filterMap.mpr ⟨Fragment.parse (x ∘ Sum.inl) i,List.mem_filterMap.mpr ⟨i,List.mem_finRange _,?_⟩,?_⟩
  · simp [live]
  · simp [same]

private theorem atKey (x : Input n w → Bool) (key : ℕ) (s : Site)
    (correct : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → (Fragment.parse (x ∘ Sum.inl) i).site=key →
      (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) = marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s)) :
    (schema n w).atSite ((frame n w).eval x) key =
      (runsAt (Fragment.list (x ∘ Sum.inl)) key).map (fun p => marked (p.record s)) := by
  let get (r : Row n) := if (frame n w).eval x (.inl (r,.inl ())) ∧ owner ((frame n w).eval x) r = key
    then some ((schema n w).read ((frame n w).eval x) r) else none
  have loop (xs : List (Fin n)) : (xs.flatMap (fun i => [(i,false),(i,true)])).filterMap get =
      (runsAt (xs.filterMap (decode x)) key).map (fun p => marked (p.record s)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,List.filterMap_append,ih]
      by_cases live : Fragment.active (x ∘ Sum.inl) i = true
      · by_cases same : (Fragment.parse (x ∘ Sum.inl) i).site = key
        · have word := correct i live same
          cases h : x (.inl (i,.inl true)) <;>
            simp [get,flag,owner_eq,live,same,h,decode,runsAt] at word ⊢ <;> exact word
        · simp [get,flag,owner_eq,live,same,decode,runsAt]
      · simp [get,flag,owner_eq,live,decode,runsAt]
  exact loop (List.finRange n)

/-- On a genuine ordered interval frame, all scalar words, row boundaries and attained
site owners of the physical section agree with the actual maximal reconstruction runs. -/
theorem frame_section (x : Input n w → Bool) (id : V ↪ ℕ) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
    (owners : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → ∃ v, (Fragment.parse (x ∘ Sum.inl) i).site = id v)
    (rows : ∀ v, runsAt (Fragment.list (x ∘ Sum.inl)) (id v) = intervals (source v))
    (bases : ∀ i v, (Fragment.parse (x ∘ Sum.inl) i).site = id v → ∀ b,
      value (fun j => x (.inr (i,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size + size v < 2^w) (one : 1 < 2^w) :
    (schema n w).Section ((frame n w).eval x) id (fun v => (intervals (source v)).map (Interval.record (prior v))) := by
  constructor
  · rintro ⟨i,b⟩ _ en
    rw [owner_eq]
    exact owners i ((flag x i b).mp en).1
  · intro v
    have correct (i : Fin n) (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = id v) :
        (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
          marked ((Fragment.parse (x ∘ Sum.inl) i).run.record (prior v)) := by
      let p := (Fragment.parse (x ∘ Sum.inl) i).run
      have hp : p ∈ intervals (source v) := rows v ▸ mem_run x (id v) i live same
      have bounds := intervals_cover (source v)
      have h₁ := bounds.oldFit p hp
      have h₂ := fit v
      apply read x i (prior v) one (bases i v same false) (bases i v same true)
      · change (prior v).work + p.oldStart < 2^w
        change (prior v).work+(prior v).incoming+size v < 2^w at h₂
        omega
      · intro j hj
        have h₃ := bounds.newFit p hp j (by simpa only [Option.mem_def] using hj)
        omega
    rw [atKey x (id v) (prior v) correct,rows,List.map_map]
    rfl

variable {R B σ : Type*} [Fintype R] [Fintype B] [Fintype σ]

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentOwnerBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

variable {V : Type*} {w n : ℕ}

/-- The enable flag identifies an actual member of the decoded chronological list. -/
theorem active_mem {x : Pin n w → Bool} {i : Fin n} (live : active x i = true) : parse x i ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,by simp [live]⟩

/-- A fragment in the global array occurs at its owner without changing any interval fields. -/
theorem mem_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {v : ℕ} (owner : a.site=v) :
    a.run ∈ siteRuns v L := by
  apply List.mem_filterMap.mpr
  exact ⟨a,ha,by simp [owner]⟩

/-- Each merged owner was already present in the original stream. The selected witness is
an actual input occurrence; the merged interval itself may be wider than that occurrence. -/
theorem coalesce_owner {L : List Parsed} {r : Parsed} (hr : r ∈ coalesce L) :
    ∃ a ∈ L, a.site = r.site := by
  have mem := (OAI.Computability.BorderVNP.Packing.SewnField.Fragment.coalesce_sites L).subset (List.mem_map.mpr ⟨r,hr,rfl⟩)
  exact List.mem_map.mp mem

/-- The two exclusive addresses used by the comparison circuit fit whenever this true
owner's old and new incidence extents fit the word. This also applies to zero-width rows. -/
theorem fits_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {key old next : ℕ}
    (owner : a.site = key) {read : Fin old → Option (Fin next)}
    (cover : Covers (siteRuns key L) read) (oldRoom : old < 2^w) (newRoom : next < 2^w) : a.Fits w := by
  have mem := mem_at_owner ha owner
  exact ⟨(cover.oldFit _ mem).trans_lt oldRoom,fun j hj => (cover.newFit _ mem j hj).trans_lt newRoom⟩

variable (key : V → ℕ) (old next : V → ℕ) (read : ∀ v, Fin (old v) → Option (Fin (next v)))

/-- Pointwise fit for all enabled raw occurrences, extracted from the true per-site covers. -/
theorem raw_fits {L : List Parsed} (owned : ∀ a ∈ L, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) L) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) :
    ∀ a ∈ L, a.Fits w := by
  intro a ha
  obtain ⟨v,hv⟩ := owned a ha
  exact fits_at_owner ha hv (cover v) (oldRoom v) (newRoom v)

/-- The actual sorter exposes a positive input witness for every coalesced owner's word,
and the exclusive ends of its merged interval fit the public word width. Only the retained
positive raw fragments need valid owner keys and bounds. -/
theorem Sorted.coalesced_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, 0 < a.run.width → ∃ v, a.site=key v)
    (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) {r : Parsed} (hr : r ∈ coalesce (list y)) :
    (∃ a ∈ list x, 0<a.run.width ∧ a.site=r.site) ∧ (∃ v, r.site=key v) ∧ r.Fits w := by
  have real {a : Parsed} (ha : a ∈ list y) : a ∈ list x ∧ 0 < a.run.width := by
    obtain ⟨mem,on⟩ := List.mem_filter.mp (h.perm.subset ha)
    exact ⟨mem,of_decide_eq_true on⟩
  obtain ⟨a,ha,site⟩ := coalesce_owner hr
  have src := real ha
  obtain ⟨v,hv⟩ := owned a src.1 src.2
  exact ⟨⟨a,src.1,src.2,site⟩,⟨v,site.symm.trans hv⟩,coalesce_fits (fun p hp => fit p (real hp).1 (real hp).2) r hr⟩

/-- A sorted stream produced from complete physical covers needs no separate arithmetic
or owner assumptions on its coalesced output. -/
theorem Sorted.covered_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) {r : Parsed}
    (hr : r ∈ coalesce (list y)) : (∃ v, r.site=key v) ∧ r.Fits w :=
  (h.coalesced_owner_fits key (fun a ha _ => owned a ha)
    (fun a ha _ => raw_fits key old next read owned cover oldRoom newRoom a ha) hr).2

/-- Every enabled row of the actual sort/merge frame is owned by a genuine site and
contains two valid exclusive addresses. This is the owner condition consumed by the
frozen-tape image at the sewn state. -/
theorem maximal_active_owner_fits (x : Pin n w → Bool)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) (i : Fin n)
    (live : active ((maximal n w).eval x) i = true) :
    let r := parse ((maximal n w).eval x) i
    (∃ v, r.site=key v) ∧ r.Fits w := by
  intro r
  have fit := raw_fits key old next read owned cover oldRoom newRoom
  have member : r ∈ list ((maximal n w).eval x) := active_mem live
  rw [maximal_list x (fun a ha _ => fit a ha)] at member
  exact (sortedFrame_values x).covered_owner_fits key old next read owned cover oldRoom newRoom member

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordCompile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {s n w : ℕ} (code : Fin s ↪ Fin (2^w))

/-- The merged interval frame is forwarded without changing its enable or data words. -/
theorem addressFrame_fragment (x : Columns s n w → Bool) (z : Fragment.Pin n w) :
    (addressFrame code).eval x (.inl z) = x (.inl z) := by simp [addressFrame,readPin]

/-- A real site lookup reads the actual selected old scalar, including leading zeroes. -/
theorem addressFrame_value (x : Columns s n w → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse (x ∘ Sum.inl) i).site = (code v).val) :
    value (fun j => (addressFrame code).eval x (.inr (i,b,j))) = value (fun j => x (.inr (v,b,j))) := by
  let table (a : Fin s) (j : Fin w) : Expr (Columns s n w) := .input (.inr (a,b,j))
  let query (r : Fin n) (j : Fin w) : Expr (Columns s n w) := .input (.inl (r,.inr (0,j)))
  have address : wordValue x (query i) = (code v).val := owner
  have h := PackedLookup.lookup_value (layout (Fin s) (Fin n)) code table query x i v address
  change value (fun j => (amount code b).eval x (i,j)) = value (fun j => x (.inr (v,b,j))) at h
  cases b <;> simpa only [addressFrame,readPin,Frame.select_eval,Frame.withInput_eval_inr,Bool.false_eq_true,
    ite_false,ite_true,parallelFrame_eval_inl,parallelFrame_eval_inr] using h

variable {σ : Type*} [Fintype σ] (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

/-- Real physical merged interval output inside the final encoder. -/
theorem source_fragment (x : σ → Bool) :
    (sourceFrame code raw col).eval x ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
  funext z
  simp [sourceFrame,together,addressFrame_fragment]

/-- The work prefix and old extent are loaded from precisely the owner of the merged slot. -/
theorem source_base (x : σ → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse ((Fragment.maximal n w).eval (raw.eval x)) i).site = (code v).val) :
    value (fun j => (sourceFrame code raw col).eval x (.inr (i,b,j))) = value (fun j => x (col (v,b,j))) := by
  let y := (together raw col).eval x
  have hy : y ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
    funext z; simp [y,together]
  have h := addressFrame_value code y i v b (hy ▸ owner)
  simpa only [sourceFrame,Frame.subst_eval,y,together,parallelFrame_eval_inr,Frame.initial_eval] using h

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew FiniteDiagonal
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {σ V : Type*} [Fintype σ] {s n w : ℕ}
    (code : Fin s ↪ Fin (2^w)) (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)
    (x : σ → Bool) (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v : V, Fin (prior v).incoming → Option (Fin (size v)))
local notation "key" => (site.trans code).trans Fin.valEmbedding

variable (owned : ∀ a ∈ (Fragment.list (raw.eval x)), ∃ v : V, a.site = (code (site v)).val)
    (cover : ∀ v : V, SewnField.Covers (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))) (source v))
    (unique : ∀ v : V, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))))
    (widths : ∀ (v : V) (b : Bool), value (fun j => x (col (site v,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v : V, (prior v).size + size v < 2^w) (one : 1 < 2^w)

include owned cover unique widths fit one in
/-- Every emitted byte and relocation tag agrees with the true site's canonical
sewing intervals, although the authentic input may list pieces in any order. -/
theorem tape_section : (schema n w).Section ((tape code raw col).eval x) key
    (fun v => (intervals (source v)).map (SewnField.Interval.record (prior v))) := by
  let g := sourceFrame code raw col
  let y := g.eval x
  let old := fun v => (prior v).incoming
  have oldRoom (v) : old v < 2^w := by
    have h := fit v
    change (prior v).work+old v+size v < 2^w at h
    omega
  have newRoom (v) : size v < 2^w := (Nat.le_add_left _ _).trans_lt (fit v)
  have rawFit := Fragment.raw_fits key old size source owned cover oldRoom newRoom
  have merged := source_fragment code raw col x
  have ev : (tape code raw col).eval x = (frame n w).eval y := funext fun z => Frame.subst_eval _ _ _ z
  rw [ev]
  apply frame_section y key prior size source _ _ _ fit one
  · intro i live
    change Fragment.active ((sourceFrame code raw col).eval x ∘ Sum.inl) i = true at live
    rw [merged] at live
    change ∃ v, (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v
    rw [merged]
    exact (Fragment.maximal_active_owner_fits key old size source (raw.eval x) owned cover oldRoom newRoom i live).1
  · intro v
    change Fragment.siteRuns (key v) (Fragment.list ((sourceFrame code raw col).eval x ∘ Sum.inl)) = _
    rw [merged]
    exact Fragment.maximal_siteRuns_of_cover _ (fun a ha _ => rawFit a ha) (key v) (source v) (cover v) (unique v)
  · intro i v owner b
    change (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v at owner
    rw [merged] at owner
    exact (source_base code raw col x i (site v) b owner).trans (widths v b)

variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (hist : Frame σ (Pins R B w))

include owned cover unique widths fit one in
/-- The jointly emitted public image agrees with the actual staged private programs. -/
theorem complete_image (before : S.Image (hist.eval x) key prior) :
    (S.append (schema n w)).Image ((complete code raw col hist).eval x) key
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have added := tape_section code raw col x site prior size source owned cover unique widths fit one
  have full := appendFrame_section S (schema n w) hist (tape code raw col) x key _ _ (before.toSection S) added
  exact full.image _ _ (fun v => (stage_rows ..).symm)

section Directory
variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {oldWidth : A → ℕ} (N : Network D A oldWidth) (lane : P ↪ Σ a, Fin (oldWidth a))
    {cw : Cable → ℕ} (bundle : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = bundle.layout.attach f)
    {ne np : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin ne) (port : U ↪ Fin np)
    {K : Type*} [Field K] {T : N.Tables K} (dir : FieldSiteDirectory N T) (loc : ∀ v, (dir.site v).Local)
    (names : N.Site ↪ Fin s)

end Directory

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnPhysicalOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew

/-- Identical named old-port rows induce the same complete pulled-back source map after
changing the presentation of their finite capacity. -/
theorem sewnRead_ports {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {bits : A → ℕ} (N : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (free : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (free f).1 = B.layout.attach f)
    {ae ap aq be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (before : A ↪ Fin ap) (other : A ↪ Fin aq)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (capacity : ap=aq)
    (same : ∀ z, (before z).val=(other z).val) (v : N.Site) :
    sewnRead N lane B gw free owner aligned oldEdge before edge port v =
      sewnRead N lane B gw free owner aligned oldEdge other edge port v := by
  subst aq
  obtain rfl : before=other := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.SewnField

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)

variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))

variable {σ : Type} [Fintype σ] {s C k w : ℕ} (F : Fields s old (groups*V) C w k w σ)
    (name : ℕ → ℕ → ℕ) (present : Fin old → σ)

variable (siteID : N.Site ↪ Fin s) (x : σ ⊕ Bool → Bool)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnTerminalHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option quotPrecheck false

variable {Z Geo : Type} [Fintype Z] [Fintype Geo] {s n w : ℕ} (S : Format)
    (code : Fin s ↪ Fin (2^w)) (raw : Frame Z (Fragment.Pin n w))

private theorem raw_eval (z : Z → Bool) (y : S.Output Geo s w w → Bool) :
    (rawFrame S raw).eval (Sum.elim z y) = raw.eval z := by
  funext i
  rw [rawFrame,Frame.subst_eval]
  congr 1
  funext j
  simp

variable {V : Type} (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
local notation "key" => (site.trans code).trans Fin.valEmbedding

/-- The shared terminal input computes the full post-sewing tape on the very same
native history used for the old geometry, work widths and extent words. -/
theorem terminalHistory_image (z : Z → Bool) (y : S.Output Geo s w w → Bool)
    (before : S.schema.Image (fun b => y (.inr b)) key prior)
    (owned : ∀ p ∈ Fragment.list (raw.eval z), ∃ v : V, p.site=(code (site v)).val)
    (cover : ∀ v, SewnField.Covers (Fragment.siteRuns (code (site v)).val (Fragment.list (raw.eval z))) (source v))
    (unique : ∀ v, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns (code (site v)).val (Fragment.list (raw.eval z))))
    (amounts : ∀ v b, value (fun j => y (.inl (.inr (site v,b,j)))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size+size v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (schema n w)).Image ((terminalHistory S code raw).eval (Sum.elim z y)) key
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have e := raw_eval S raw z y
  have old : (earlier S).eval (Sum.elim z y) = (fun b => y (.inr b)) := by funext b; simp [earlier]
  exact complete_image code (rawFrame S raw) (oldAmount S) (Sum.elim z y) site prior size source
    (by rw [e]; exact owned) (by rw [e]; exact cover) (by rw [e]; exact unique)
    amounts fit one S.schema (earlier S) (old.symm ▸ before)

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnGridTerminal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies=R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "lane" => groupedLane G V hV groups copies count
local notation "params" => (⟨R,r,G.program.length+t,link,g,V⟩ : FieldExport.Params)
local notation "room" => gridRoom G hV
local notation "out" => FieldExport.finalLayout params h
local notation "rowPort" => (finProdFinEquiv : Fin groups × Fin V ≃ Fin (groups*V)).toEmbedding
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ Geo : Type} [Fintype σ] [Fintype Geo] {s C k w : ℕ}
    (F : Fields s old (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
    (S : Format) (siteID : N.Site ↪ Fin s) (oldEdge : N.Edge ↪ Fin old)
    {a : ℕ} (oldPort : (Fin groups × Fin V) ↪ Fin a) (progs : Site.Programs N)
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "B" => FieldExport.fields F params name
local notation "raw" => physicalOperands G hV count hg small F name present
local notation "key" => (siteID.trans F.sites).trans Fin.valEmbedding
local notation "restored" => sewnPrograms N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port progs

/-- The physically compiled chronological history on the exact field names and the
actual private old input order, after restoration of all closed, live and padding lanes. -/
theorem terminal_joint_image (x : σ ⊕ Bool → Bool) (y : S.Output Geo s w w → Bool)
    (zero : x (.inr false)=false) (capacity : groups*V=a) (same : ∀ p, (finProdFinEquiv p).val=(oldPort p).val)
    (previous : Views.EndpointData N F siteID oldEdge rowPort (x ∘ Sum.inl))
    (post : Views.EndpointData out B siteID edge port x)
    (occupied : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (history : S.schema.Image (fun z => y (.inr z)) key (fun v => (progs v).program))
    (widths : ∀ v b, value (fun j => y (.inl (.inr (siteID v,b,j)))) =
      if b then (progs v).program.size else (progs v).program.work)
    (fit : ∀ v, (progs v).program.size + incoming out v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (Sewn.schema (2*old+6*(R+1)*V) w)).Image
      ((Sewn.terminalHistory S F.sites raw).eval (Sum.elim x y)) key (fun v => ((restored) v).program) := by
  have oldFit (v) : incoming N v < 2^w := by
    have b := fit v
    change (progs v).program.work + (progs v).program.incoming + incoming out v < 2^w at b
    rw [(progs v).size] at b
    omega
  have newFit (v) : incoming out v < 2^w := (Nat.le_add_left _ _).trans_lt (fit v)
  have real := physicalOperands_image G hV count N h hg small oldEdge rowPort F name present siteID x zero
    (fun _ => rfl) previous post occupied oldFit newFit
  let source := sewnRead N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner
    (h.groupAligned hg room) oldEdge oldPort edge port
  have castRead (v) := sewnRead_ports N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner
    (h.groupAligned hg room) oldEdge rowPort oldPort edge port capacity same v
  let readOld := fun v => source v ∘ Fin.cast (progs v).size
  apply Sewn.terminalHistory_image S F.sites raw siteID (fun v => (progs v).program) (incoming out)
    readOld x y history real.1 _ _ widths fit one
  · intro v
    have cov := (real.2 v).1
    rw [castRead v] at cov
    let actual := Fragment.siteRuns ((F.sites (siteID v)).val) (Fragment.list ((raw).eval x))
    have lift {a b : ℕ} (h : a=b) (f : Fin b → Option (Fin (incoming out v))) (ok : Covers actual f) :
        Covers actual (f ∘ Fin.cast h) := by subst b; exact ok
    exact lift (progs v).size (source v) cov
  · intro v
    rw [(progs v).size]
    exact (real.2 v).2

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalStagedHistorySource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.CellAddressCircuit VPVNP.VerifierNetwork

variable {Z H Out Γ : Type} [Fintype Z] [Fintype H] [Fintype Out] [Fintype Γ]
    {s w : ℕ} (history : Frame ((Z ⊕ Bool) ⊕ H) Out)

/-- The projected chronological bank reads exactly its original shared
inputs on every execution of the actual new-extent computation. -/
theorem stagedHistory_eval {m n C d k : ℕ} (F : Fields s m n C d k w (Z ⊕ Bool))
    (source : Frame Γ (Z ⊕ Bool)) (x : Γ → Bool) (h : H → Bool) :
    (stagedHistory history).eval (Sum.elim ((stagedSource F source).eval x) h) =
      history.eval (Sum.elim (source.eval x) h) := by
  funext o
  simp only [stagedHistory,Frame.subst_eval]
  congr 1
  funext z
  rcases z with z | z
  · exact (Frame.initial_eval ..).trans (OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.staged_old F source x z)
  · exact Frame.initial_eval ..

end PackedHistoryCircuit.TerminalCells

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.TerminalCells

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalStagedSewnImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork PackedHistoryCircuit.TerminalCells
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies=R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "lane" => groupedLane G V hV groups copies count
local notation "params" => (⟨R,r,G.program.length+t,link,g,V⟩ : FieldExport.Params)
local notation "room" => gridRoom G hV
local notation "out" => FieldExport.finalLayout params h
local notation "rowPort" => (finProdFinEquiv : Fin groups × Fin V ≃ Fin (groups*V)).toEmbedding
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ Geo : Type} [Fintype σ] [Fintype Geo] {s C k w : ℕ}
    (F : Fields s old (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
    (S : Format) (siteID : N.Site ↪ Fin s) (oldEdge : N.Edge ↪ Fin old)
    {a : ℕ} (oldPort : (Fin groups × Fin V) ↪ Fin a) (progs : Site.Programs N)
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "B" => FieldExport.fields F params name
local notation "raw" => physicalOperands G hV count hg small F name present
local notation "key" => (siteID.trans F.sites).trans Fin.valEmbedding
local notation "restored" => sewnPrograms N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port progs

/-- The final signed emitter reads its genuine post-sewing chronological tape on
the bus with the new per-site extents. The public fragment compiler still reads
the old geometry columns and their real occupation bits on this bus. -/
theorem reductionHelperce0d81e98b0e {Γ : Type} [Fintype Γ] (src : Frame Γ (σ ⊕ Bool)) (input : Γ → Bool) (y : S.Output Geo s w w → Bool)
    (zero : src.eval input (.inr false)=false) (capacity : groups*V=a) (same : ∀ p, (finProdFinEquiv p).val=(oldPort p).val)
    (previous : Views.EndpointData N F siteID oldEdge rowPort (src.eval input ∘ Sum.inl))
    (post : Views.EndpointData out B siteID edge port (src.eval input))
    (occupied : ∀ i, src.eval input (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (history : S.schema.Image (fun z => y (.inr z)) key (fun v => (progs v).program))
    (widths : ∀ v b, value (fun j => y (.inl (.inr (siteID v,b,j)))) =
      if b then (progs v).program.size else (progs v).program.work)
    (fit : ∀ v, (progs v).program.size + incoming out v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (Sewn.schema (2*old+6*(R+1)*V) w)).Image
      ((stagedHistory (Sewn.terminalHistory S F.sites raw)).eval (Sum.elim ((stagedSource B src).eval input) y)) key (fun v => ((restored) v).program) := by
  rw [stagedHistory_eval (Sewn.terminalHistory S F.sites raw) B src input y]
  exact terminal_joint_image G hV count N h hg small F name present S siteID oldEdge oldPort progs
    (src.eval input) y zero capacity same previous post occupied history widths fit one

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.Packing
open OAI.Computability.BorderVNP.Packing.SewnField
open OAI.Computability.BorderVNP.Packing.SewnField.Grid
open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork PackedHistoryCircuit.TerminalCells
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies=R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "lane" => groupedLane G V hV groups copies count
local notation "params" => (⟨R,r,G.program.length+t,link,g,V⟩ : FieldExport.Params)
local notation "room" => gridRoom G hV
local notation "out" => FieldExport.finalLayout params h
local notation "rowPort" => (finProdFinEquiv : Fin groups × Fin V ≃ Fin (groups*V)).toEmbedding
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding
variable {σ Geo : Type} [Fintype σ] [Fintype Geo] {s C k w : ℕ}
    (F : Fields s old (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
    (S : Format) (siteID : N.Site ↪ Fin s) (oldEdge : N.Edge ↪ Fin old)
    {a : ℕ} (oldPort : (Fin groups × Fin V) ↪ Fin a) (progs : Site.Programs N)
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "B" => FieldExport.fields F params name
local notation "raw" => physicalOperands G hV count hg small F name present
local notation "key" => (siteID.trans F.sites).trans Fin.valEmbedding
local notation "restored" => sewnPrograms N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port progs
theorem solution {Γ : Type} [Fintype Γ] (src : Frame Γ (σ ⊕ Bool)) (input : Γ → Bool) (y : S.Output Geo s w w → Bool)
    (zero : src.eval input (.inr false)=false) (capacity : groups*V=a) (same : ∀ p, (finProdFinEquiv p).val=(oldPort p).val)
    (previous : Views.EndpointData N F siteID oldEdge rowPort (src.eval input ∘ Sum.inl))
    (post : Views.EndpointData out B siteID edge port (src.eval input))
    (occupied : ∀ i, src.eval input (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (history : S.schema.Image (fun z => y (.inr z)) key (fun v => (progs v).program))
    (widths : ∀ v b, value (fun j => y (.inl (.inr (siteID v,b,j)))) =
      if b then (progs v).program.size else (progs v).program.work)
    (fit : ∀ v, (progs v).program.size + incoming out v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (Sewn.schema (2*old+6*(R+1)*V) w)).Image
      ((stagedHistory (Sewn.terminalHistory S F.sites raw)).eval (Sum.elim ((stagedSource B src).eval input) y)) key (fun v => ((restored) v).program) := by
  first
  | exact @OAI.Computability.BorderVNP.Packing.SewnField.Grid.reductionHelperce0d81e98b0e
  | apply OAI.Computability.BorderVNP.Packing.SewnField.Grid.reductionHelperce0d81e98b0e <;> assumption
end
