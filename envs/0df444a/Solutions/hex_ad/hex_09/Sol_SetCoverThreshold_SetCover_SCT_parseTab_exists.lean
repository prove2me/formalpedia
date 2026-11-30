-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.parseTab_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:00.897973+00:00
-- url     : https://prove2.me/submissions/0f725363-00b8-4143-a1eb-e6b4f2f8e2d3

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_PARSE

open CookPvsNP Turing.MultiTapeTM

abbrev Lit := Bool × ℕ
abbrev encLit : Lit ↪ List Bool := encPair encBool encUnary
abbrev CState := Bool × Bool × List Lit × List (List Lit)
abbrev encCS : CState ↪ List Bool :=
  encPair encBool (encPair encBool (encPair (encList encLit) (encList (encList encLit))))

def incHead (cur : List Lit) : List Lit :=
  if cur.isEmpty then [] else ((cur.headD (false, 0)).1, (cur.headD (false, 0)).2 + 1) :: cur.tail

def cstep (st : CState) (b : Bool) : CState :=
  if st.1 then
    if st.2.1 then
      if b then (false, false, [], st.2.2.1.reverse :: st.2.2.2)
      else (false, false, incHead st.2.2.1, st.2.2.2)
    else (false, false, (!b, 0) :: st.2.2.1, st.2.2.2)
  else (true, b, st.2.2.1, st.2.2.2)

def parseC (w : List Bool) : List (List Lit) :=
  (w.foldl cstep (false, false, [], [])).2.2.2.reverse

@[fun_prop] theorem incHead_poly : ComputableInPolyTime incHead (encList encLit) (encList encLit) := by
  unfold incHead
  fun_prop

theorem cstep_poly : ComputableInPolyTime (fun p : CState × Bool => cstep p.1 p.2)
    (encPair encCS encBool) encCS := by
  unfold cstep
  fun_prop


theorem lenB (b : Bool) : (encBool b).length = 1 := rfl

theorem lenU (n : ℕ) : (encUnary n).length = n := by simp

theorem encList_append' {α : Type} (e : α ↪ List Bool) (l₁ l₂ : List α) :
    encList e (l₁ ++ l₂) = encList e l₁ ++ encList e l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih]

theorem lenRev {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l.reverse).length = (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, encList_append', List.length_append, ih]
    simp only [encList_cons, encList_nil, List.length_append, List.length_nil]
    omega

theorem lenCons {α : Type} (e : α ↪ List Bool) (a : α) (l : List α) :
    (encList e (a :: l)).length = 2 * (e a).length + 1 + (encList e l).length := by
  simp only [encList_cons, List.length_append, length_frame]

theorem incHead_growth (cur : List Lit) :
    (encList encLit (incHead cur)).length ≤ (encList encLit cur).length + 4 := by
  cases cur with
  | nil => simp [incHead]
  | cons a t =>
    simp only [incHead, List.isEmpty_cons, Bool.false_eq_true, if_false, List.headD_cons,
      List.tail_cons, lenCons, length_encPair, lenB, lenU]
    omega

theorem parseC_poly : ComputableInPolyTime parseC encBits (encList (encList encLit)) := by
  have hfold : ComputableInPolyTime (fun w : List Bool => w.foldl cstep (false, false, [], []))
      encBits encCS := by
    refine .of_tidy (ComputableTidilyInPolyTime.foldl_of_bounded_growth
      (encA := encBool) (encL := encBits) (growth := 16)
      (ComputableInPolyTime.id').tidy (ComputableInPolyTime.const _).tidy cstep_poly.tidy ?_)
    intro st b
    rcases st with ⟨p, q, cur, acc⟩
    have hi := incHead_growth cur
    have hr := lenRev encLit cur
    unfold cstep
    split_ifs <;> simp only [length_encPair, lenB, lenU, lenCons, encList_nil, List.length_nil]
      at hi hr ⊢ <;> omega
  unfold parseC
  fun_prop

theorem ones_spec (n : ℕ) (s : Bool) (m : ℕ) (cur : List Lit) (acc : List (List Lit)) :
    ((List.replicate n SatSym.one).flatMap satBits).foldl cstep (false, false, (s, m) :: cur, acc)
      = (false, false, (s, m + n) :: cur, acc) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, List.foldl_append]
    simp only [satBits, List.foldl_cons, List.foldl_nil, cstep, incHead, if_true, if_false,
      Bool.false_eq_true, List.isEmpty_cons, List.headD_cons, List.tail_cons]
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 n]

theorem lit_spec (l : Lit) (cur : List Lit) (acc : List (List Lit)) :
    ((encodeLiteral l).flatMap satBits).foldl cstep (false, false, cur, acc)
      = (false, false, l :: cur, acc) := by
  rcases l with ⟨s, n⟩
  simp only [encodeLiteral, List.flatMap_cons, List.foldl_append]
  have h0 : (satBits (if s = true then SatSym.pos else SatSym.neg)).foldl cstep
      (false, false, cur, acc) = (false, false, (s, 0) :: cur, acc) := by
    cases s <;> simp [satBits, cstep]
  rw [h0, ones_spec]
  simp

theorem clause_spec (C : List Lit) (cur : List Lit) (acc : List (List Lit)) :
    ((C.flatMap encodeLiteral).flatMap satBits).foldl cstep (false, false, cur, acc)
      = (false, false, C.reverse ++ cur, acc) := by
  induction C generalizing cur with
  | nil => simp
  | cons l C ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.foldl_append, lit_spec, ih]
    simp

theorem cnf_spec (F : CNF) (acc : List (List Lit)) :
    ((encodeCNF F).flatMap satBits).foldl cstep (false, false, [], acc)
      = (false, false, [], F.reverse ++ acc) := by
  induction F generalizing acc with
  | nil => simp [encodeCNF]
  | cons C F ih =>
    have h1 : encodeCNF (C :: F) = (C.flatMap encodeLiteral ++ [SatSym.endClause]) ++ encodeCNF F := by
      simp [encodeCNF]
    rw [h1, List.flatMap_append, List.flatMap_append, List.foldl_append, List.foldl_append,
      clause_spec]
    have h2 : ([SatSym.endClause].flatMap satBits).foldl cstep (false, false, C.reverse ++ [], acc)
        = (false, false, [], C :: acc) := by simp [satBits, cstep]
    rw [h2, ih]
    simp

theorem parseC_spec (F : CNF) : parseC ((encodeCNF F).flatMap satBits) = F := by
  unfold parseC
  rw [cnf_spec]
  simp

/-! ### Tables -/

abbrev TState := Bool × List ℕ × List (List ℕ)
abbrev encTS : TState ↪ List Bool :=
  encPair encBool (encPair (encList encUnary) (encList (encList encUnary)))

def incH (row : List ℕ) : List ℕ :=
  if row.isEmpty then [] else (row.headD 0 + 1) :: row.tail

@[fun_prop] theorem incH_poly : ComputableInPolyTime incH (encList encUnary) (encList encUnary) := by
  unfold incH
  fun_prop

def tstep (st : TState) (b : Bool) : TState :=
  if st.1 then
    if b then (true, incH st.2.1, st.2.2) else (false, st.2.1, st.2.2)
  else
    if b then (true, 0 :: st.2.1, st.2.2) else (false, [], st.2.1.reverse :: st.2.2)

def parseT (w : List Bool) : List (List ℕ) :=
  (w.foldl tstep (false, [], [])).2.2.reverse

theorem tstep_poly : ComputableInPolyTime (fun p : TState × Bool => tstep p.1 p.2)
    (encPair encTS encBool) encTS := by
  unfold tstep
  fun_prop

theorem incH_growth (row : List ℕ) :
    (encList encUnary (incH row)).length ≤ (encList encUnary row).length + 2 := by
  cases row with
  | nil => simp [incH]
  | cons a t =>
    simp only [incH, List.isEmpty_cons, Bool.false_eq_true, if_false, List.headD_cons,
      List.tail_cons, lenCons, lenU]
    omega

theorem parseT_poly : ComputableInPolyTime parseT encBits (encList (encList encUnary)) := by
  have hfold : ComputableInPolyTime (fun w : List Bool => w.foldl tstep (false, [], []))
      encBits encTS := by
    refine .of_tidy (ComputableTidilyInPolyTime.foldl_of_bounded_growth
      (encA := encBool) (encL := encBits) (growth := 8)
      (ComputableInPolyTime.id').tidy (ComputableInPolyTime.const _).tidy tstep_poly.tidy ?_)
    intro st b
    rcases st with ⟨p, row, acc⟩
    have hi := incH_growth row
    have hr := lenRev encUnary row
    unfold tstep
    split_ifs <;> simp only [length_encPair, lenB, lenU, lenCons, encList_nil, List.length_nil]
      at hi hr ⊢ <;> omega
  unfold parseT
  fun_prop

theorem trues_spec (j n : ℕ) (row : List ℕ) (acc : List (List ℕ)) :
    (List.replicate j true).foldl tstep (true, n :: row, acc) = (true, (n + j) :: row, acc) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [tstep, if_true, incH, List.isEmpty_cons, Bool.false_eq_true, if_false,
      List.headD_cons, List.tail_cons]
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 j]

theorem entry_spec {k : ℕ} (j : Fin k) (row : List ℕ) (acc : List (List ℕ)) :
    (optFinBits (some j)).foldl tstep (false, row, acc) = (false, j.val :: row, acc) := by
  simp only [optFinBits, List.foldl_cons, List.foldl_append, tstep, if_true, if_false,
    Bool.false_eq_true]
  rw [trues_spec]
  simp

theorem row_spec {k : ℕ} (r : List (Fin k)) (row : List ℕ) (acc : List (List ℕ)) :
    ((r.map some).flatMap optFinBits).foldl tstep (false, row, acc)
      = (false, (r.map Fin.val).reverse ++ row, acc) := by
  induction r generalizing row with
  | nil => simp
  | cons j r ih =>
    rw [List.map_cons, List.flatMap_cons, List.foldl_append, entry_spec, ih]
    simp

theorem tab_spec {k : ℕ} (T : List (List (Fin k))) (acc : List (List ℕ)) :
    (tbits T).foldl tstep (false, [], acc) = (false, [], (T.map (List.map Fin.val)).reverse ++ acc) := by
  induction T generalizing acc with
  | nil => simp [tbits, encodeTable]
  | cons r T ih =>
    have h1 : tbits (r :: T) = ((r.map some).flatMap optFinBits ++ optFinBits (none : Option (Fin k)))
        ++ tbits T := by
      simp [tbits, encodeTable, List.flatMap_append]
    have h2 : (optFinBits (none : Option (Fin k))).foldl tstep
        (false, (r.map Fin.val).reverse ++ [], acc) = (false, [], r.map Fin.val :: acc) := by
      simp [optFinBits, tstep]
    rw [h1, List.foldl_append, List.foldl_append, row_spec, h2, ih]
    simp

theorem parseT_spec {k : ℕ} (T : List (List (Fin k))) : parseT (tbits T) = T.map (List.map Fin.val) := by
  unfold parseT
  rw [tab_spec]
  simp


/-! ### The encoder -/

def litBits (l : Lit) : List Bool :=
  false :: (!l.1) :: (List.replicate l.2 [true, false]).flatten

def encF (F : CNF) : List Bool :=
  F.flatMap fun C => C.flatMap litBits ++ [true, true]

theorem encF_eq (F : CNF) : encF F = (encodeCNF F).flatMap satBits := by
  have hl : ∀ l : Lit, litBits l = (encodeLiteral l).flatMap satBits := by
    rintro ⟨s, n⟩
    simp only [litBits, encodeLiteral, List.flatMap_cons]
    have hr : (List.replicate n [true, false]).flatten
        = (List.replicate n SatSym.one).flatMap satBits := by
      induction n with
      | zero => simp
      | succ n ih => simp [List.replicate_succ, satBits, ih]
    rw [hr]
    cases s <;> simp [satBits]
  have hc : ∀ C : List Lit, C.flatMap litBits = (C.flatMap encodeLiteral).flatMap satBits := by
    intro C
    induction C with
    | nil => simp
    | cons l C ih => simp [List.flatMap_append, hl l, ih]
  induction F with
  | nil => simp [encF, encodeCNF]
  | cons C F ih =>
    have h1 : encodeCNF (C :: F) = (C.flatMap encodeLiteral ++ [SatSym.endClause]) ++ encodeCNF F := by
      simp [encodeCNF]
    have h2 : encF (C :: F) = (C.flatMap litBits ++ [true, true]) ++ encF F := by
      simp [encF]
    rw [h1, h2, ih, hc C]
    simp [List.flatMap_append, satBits]

theorem encF_poly_list : ComputableInPolyTime encF (encList (encList encLit)) (encList encBool) := by
  unfold encF litBits
  fun_prop

end SetCoverThreshold.SetCover.SCT.P_PARSE

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP Turing.MultiTapeTM

theorem parseCNF_exists_pf : ∃ pY : List Bool → List (List (Bool × ℕ)),
    ComputableInPolyTime pY encBits (encList (encList (encPair encBool encUnary))) ∧
      ∀ F : CNF, pY ((encodeCNF F).flatMap satBits) = F :=
  ⟨P_PARSE.parseC, P_PARSE.parseC_poly, P_PARSE.parseC_spec⟩

theorem encodeCNF_poly_pf :
    ComputableInPolyTime (fun F : CNF => (encodeCNF F).flatMap satBits)
      (encList (encList (encPair encBool encUnary))) encBits := by
  have h := (bits_encList_polyTime encBool).2.comp P_PARSE.encF_poly_list
  have he : (fun F : CNF => (encodeCNF F).flatMap satBits) = P_PARSE.encF := by
    funext F
    exact (P_PARSE.encF_eq F).symm
  rw [he]
  exact h

theorem parseTab_exists_pf : ∃ pT : List Bool → List (List ℕ),
    ComputableInPolyTime pT encBits (encList (encList encUnary)) ∧
      ∀ (k : ℕ) (T : List (List (Fin k))), pT (tbits T) = T.map (List.map Fin.val) :=
  ⟨P_PARSE.parseT, P_PARSE.parseT_poly, fun _ T => P_PARSE.parseT_spec T⟩

end SetCoverThreshold.SetCover.SCT


open CookPvsNP Turing.MultiTapeTM SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution : ∃ pT : List Bool → List (List ℕ),
    ComputableInPolyTime pT encBits (encList (encList encUnary)) ∧
      ∀ (k : ℕ) (T : List (List (Fin k))), pT (tbits T) = T.map (List.map Fin.val) := by
  apply SetCoverThreshold.SetCover.SCT.parseTab_exists_pf <;> assumption
