-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_by_entries
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:11:35.052751+00:00
-- url     : https://prove2.me/submissions/ad8fd6c2-32a8-4463-8fef-ae5803fef749

import Definitions.hex_0b.hex_0f.Def_DynApproxIdx_Main_NativeFaithfulEntries

open DynApproxIdx.Main DynApproxIdx.Main.NativeFaithfulEntries

theorem tree (op : FragmentPass) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (t : OrderedNameTable.Node) :
    PreparedParseContexts.faithful op dec name (SignatureArena.encode t) ↔ ∀ e∈t.contents,leafOK op dec name e := by
  induction t with
  | leaf x m => obtain ⟨k,id⟩:=x;simp [SignatureArena.encode,PreparedParseContexts.faithful,MeasuredSequence.Tree.contents,leafOK]
  | two h c m a b ia ib => simp [SignatureArena.encode,PreparedParseContexts.faithful,MeasuredSequence.Tree.contents,ia,ib,or_imp,forall_and]
  | three h c m a b d ia ib id => simp [SignatureArena.encode,PreparedParseContexts.faithful,MeasuredSequence.Tree.contents,ia,ib,id,or_imp,forall_and,and_assoc]

theorem solution : NativeFaithfulEntries.Spec := by
  intro op dec name x
  cases x with
  | none => simp [MeasuredSequence.flatten]
  | some t => simp [MeasuredSequence.flatten,tree]
