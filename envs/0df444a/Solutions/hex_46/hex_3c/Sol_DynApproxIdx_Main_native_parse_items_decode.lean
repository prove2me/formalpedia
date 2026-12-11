-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_items_decode
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T14:00:06.613013+00:00
-- url     : https://prove2.me/submissions/45a81a10-f09f-465e-8827-e37d9a64db76

import Definitions.hex_4c.hex_9f.Def_DynApproxIdx_Main_NativeParseItemsDecode

open DynApproxIdx.Main DynApproxIdx.Main.NativeParseItemsDecode
open DynApproxIdx.Main.NumericParsePass
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.NativeInternedParsePass

private theorem index_inj {L : List ParseSymbol} (u : L.Nodup) {i j : ℕ} {a b : ParseSymbol}
    (hi : L[i]?=some a) (hj : L[j]?=some b) : i=j ↔ a=b := by
  constructor
  · intro eq
    subst j
    exact Option.some.inj (hi.symm.trans hj)
  · intro eq
    subst b
    obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp hi
    exact (List.getElem?_inj len u).mp (hi.trans hj.symm)

private def rowRel (L : List ParseSymbol) (r : ℕ×ℕ) (s : ParseSymbol×ℕ) :=
  L[r.1]?=some s.1 ∧ r.2=s.2

private theorem rows_ok (L : List ParseSymbol) (nd : L.Nodup) {ids : List ℕ} {ss : List ParseSymbol}
    (validIds : spells L ids ss) : List.Forall₂ (rowRel L) (rows ids) (parseRuns ss) := by
  induction validIds with
  | nil => exact .nil
  | @cons i x ids ss hi tail ih =>
    cases a : rows ids with
    | nil =>
      rw [a] at ih
      have b : parseRuns ss=[] := List.forall₂_nil_left_iff.mp ih
      simp only [rows,a,parseRuns,b]
      exact .cons ⟨hi,rfl⟩ .nil
    | cons rr rs =>
      obtain ⟨j,n⟩ := rr
      rw [a] at ih
      cases b : parseRuns ss with
      | nil => rw [b] at ih; cases ih
      | cons q qs =>
        obtain ⟨y,m⟩ := q
        rw [b] at ih
        cases ih with
        | cons h ht =>
          obtain ⟨h0,h1⟩ := h
          change L[j]?=some y at h0
          change n=m at h1
          have same := index_inj nd hi h0
          by_cases eq : i=j
          · have c := same.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_true]
            exact .cons ⟨h0,by simp [h1]⟩ ht
          · have c := same.not.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_false]
            exact .cons ⟨hi,rfl⟩ (.cons ⟨h0,h1⟩ ht)

private theorem run_items (L : List ParseSymbol) (nd : L.Nodup) (ids : List ℕ) (ss : List ParseSymbol)
    (rel : spells L ids ss) :
    List.Forall₂ (fun item sym=>target L item=some sym) (runItems ids) (runLevel ss) := by
  have g := rows_ok L nd rel
  unfold runItems runLevel
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply g.imp
  intro r s h
  simp [target,decode,h.1,h.2]

private theorem half_items (L : List ParseSymbol) (side : ℕ→Bool) (S : Finset ParseSymbol)
    (test : ∀ i x,L[i]?=some x → (side i=true ↔ x∈S)) (ids : List ℕ) (ss : List ParseSymbol)
    (g : spells L ids ss) :
    List.Forall₂ (fun item sym=>target L item=some sym) (halfItems side ids) (halfLevel S ss) := by
  induction ids using halfItems.induct side generalizing ss with
  | case1 => cases g; exact .nil
  | case2 x =>
    cases g with
    | cons hi t => cases t; exact .cons hi .nil
  | case3 i j rest pass ih =>
    cases g with
    | cons a t =>
      cases t with
      | cons b t =>
        have yes : side i=true ∧ side j=false := by simpa using pass
        have use := (test _ _ a).mp yes.1
        have no : _ ∉ S := fun h => by
          have := (test _ _ b).mpr h
          rw [yes.2] at this
          contradiction
        simp only [halfItems,pass,ite_true,halfLevel,use,no,not_false_eq_true,and_self]
        exact .cons (by simp [target,decode,a,b]) (ih _ t)
  | case4 i j rest fail ih =>
    cases g with
    | cons a t =>
      cases t with
      | cons b t =>
        rename_i y tailS
        rename_i x
        have no : ¬(x∈S ∧ y∉S) := by
          intro h
          have pi := (test _ _ a).mpr h.1
          have pj : side j=false := by
            cases e : side j <;> simp_all only [Bool.true_eq_false]
            exact h.2 ((test _ _ b).mp e)
          exact fail (by simp [pi,pj])
        simp only [halfItems,fail,ite_false,halfLevel,no]
        exact .cons a (ih _ (.cons b t))

theorem solution : NativeParseItemsDecode.Spec := by
  intro mode L S side ids ss nd rel test
  cases mode with
  | runs => exact run_items L nd ids ss rel
  | pairs => exact half_items L side S (test rfl) ids ss rel
