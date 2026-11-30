-- Prove2me | solution 1 for ShiAuthentication.BA.bb_of_ba
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:50:55.246371+00:00
-- url     : https://prove2.me/submissions/88b0c6d6-581f-4710-868a-1d4db2a57295

import Definitions.hex_9f.hex_12.Def_ShiAuthentication_BA_Execution

set_option autoImplicit false

namespace ShiAuthentication.BA.N12B

open ShiAuthentication.BA

/-- Derivability is preserved when known terms are replaced by a set that contains them, up to
public numbers (which are derivable anyway). -/
theorem derivable_replace {cap : ℕ → Prop} {K K' : Set Msg}
    (hK : ∀ x ∈ K, x ∈ K' ∨ ∃ k, x = Msg.num k) {m : Msg}
    (h : Derivable cap K m) : Derivable cap K' m := by
  induction h with
  | known hm =>
    rcases hK _ hm with h | ⟨k, rfl⟩
    · exact .known h
    · exact .num k
  | num k => exact .num k
  | key k => exact .key k
  | nil => exact .nil
  | cons _ _ iha ihb => exact .cons iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | body _ ih => exact .body ih
  | sign hc _ ih => exact .sign hc ih

/-- Shift all received-message references by one round. -/
def shiftE : Expr → Expr
  | .num k => .num k
  | .key k => .key k
  | .nil => .nil
  | .cons a b => .cons (shiftE a) (shiftE b)
  | .recv r i => .recv (r + 1) i
  | .fst a => .fst (shiftE a)
  | .snd a => .snd (shiftE a)
  | .body a => .body (shiftE a)
  | .signOwn a => .signOwn (shiftE a)

theorem eval_shiftE (own : ℕ) (row : List (Option Msg)) (v : View) (e : Expr) :
    Expr.eval own (row :: v) (shiftE e) = Expr.eval own v e := by
  induction e with
  | num k => rfl
  | key k => rfl
  | nil => rfl
  | cons a b iha ihb => simp only [shiftE, Expr.eval, iha, ihb]
  | recv r i => simp [shiftE, Expr.eval]
  | fst a ih => simp only [shiftE, Expr.eval, ih]
  | snd a ih => simp only [shiftE, Expr.eval, ih]
  | body a ih => simp only [shiftE, Expr.eval, ih]
  | signOwn a ih => simp only [shiftE, Expr.eval, ih]

/-- The number encoding a bit. -/
def bitN (b : Bool) : ℕ := if b then 1 else 0

/-- The bit received from the sender: `1` for the message `1`, else `0`. -/
def bitOf (m : Option Msg) : Bool := decide (m = some (Msg.num 1))

/-- The BA input a party uses after the first round. -/
def senderBit (I : LocalInit) (row : List (Option Msg)) : Bool :=
  if I.sender = some I.self then I.input.getD false
  else bitOf (row.getD (I.sender.getD 0) none)

/-- The BA initial data derived from the broadcast initial data and the first-round row. -/
def baInit (I : LocalInit) (row : List (Option Msg)) : LocalInit :=
  { I with input := some (senderBit I row), sender := none }

/-- The broadcast protocol obtained from a BA protocol. -/
def bbProt (P : Protocol Bool) : Protocol Bool where
  send I v := match v with
    | [] => if I.sender = some I.self then
        List.replicate I.n (some (Expr.num (bitN (I.input.getD false)))) else []
    | row :: v' => (P.send (baInit I row) v').map (Option.map shiftE)
  decide I v := match v with
    | [] => none
    | row :: v' => P.decide (baInit I row) v'

theorem viewAt_succ {n : ℕ} (tr : Trace n) (j : Fin n) (r : ℕ) :
    viewAt tr j (r + 1) = ((List.finRange n).map fun i => tr 0 i j) ::
      viewAt (fun r' => tr (r' + 1)) j r := by
  simp only [viewAt, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem viewAt_zero {n : ℕ} (tr : Trace n) (j : Fin n) : viewAt tr j 0 = [] := rfl

end ShiAuthentication.BA.N12B

open ShiAuthentication.BA ShiAuthentication.BA.N12B

theorem solution (n t : ℕ) (G : AuthGraph n) (mode : Knowledge) (h : BAPossible mode t G)
    (S : Fin n) : BBPossible mode t G S := by
  obtain ⟨P, T, hP⟩ := h
  refine ⟨bbProt P, T + 1, ?_⟩
  intro vk hvk c F hF session κ henc tr hrun
  classical
  set s := bbSetup mode G t vk S c F session κ with hs
  let bv : Fin n → Bool := fun i => if i = S then c else bitOf (tr 0 S i)
  set s' := baSetup mode G t vk bv F session κ with hs'
  let tr' : Trace n := fun r => tr (r + 1)
  let row0 : Fin n → List (Option Msg) := fun j => (List.finRange n).map fun i => tr 0 i j
  -- the derived initial data are the BA initial data
  have hinit : ∀ j : Fin n, baInit (s.init j) (row0 j) = s'.init j := by
    intro j
    have hrow : (row0 j)[S.val]? = some (tr 0 S j) := by
      simp [row0]
    by_cases hj : j = S
    · subst hj
      simp [baInit, senderBit, Setup.init, s, s', bbSetup, baSetup, bv]
      all_goals exact ⟨rfl, by cases mode <;> rfl⟩
    · have hne : ¬ (S.val = j.val) := fun h => hj (Fin.ext h).symm
      simp [baInit, senderBit, Setup.init, s, s', bbSetup, baSetup, bv, hj, hne, hrow,
        List.getD_eq_getElem?_getD]
      all_goals exact ⟨rfl, by cases mode <;> rfl⟩
  have hview : ∀ j r, viewAt tr j (r + 1) = row0 j :: viewAt tr' j r := fun j r => viewAt_succ tr j r
  have hdec : ∀ j r, (bbProt P).decide (s.init j) (viewAt tr j (r + 1)) =
      P.decide (s'.init j) (viewAt tr' j r) := by
    intro j r; rw [hview]; simp only [bbProt]; rw [hinit]
  have hdec0 : ∀ j, (bbProt P).decide (s.init j) (viewAt tr j 0) = none := fun j => rfl
  -- honest messages correspond
  have hmsg : ∀ r (i j : Fin n), honestMsg (bbProt P) s tr (r + 1) i j = honestMsg P s' tr' r i j := by
    intro r i j
    unfold honestMsg
    rw [hview]
    simp only [bbProt]
    rw [hinit]
    have hgd : ∀ (l : List (Option Expr)) (k : ℕ),
        (l.map (Option.map shiftE)).getD k none = (l.getD k none).map shiftE := by
      intro l k
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases l[k]? <;> simp
    rw [hgd]
    cases (P.send (s'.init i) (viewAt tr' i r)).getD j.val none with
    | none => rfl
    | some e => simp [eval_shiftE]; rfl
  have hrun' : IsRun P s' tr' := by
    refine ⟨fun r i j hi => ?_, fun r i j hi hj m hm => ?_⟩
    · show tr (r + 1) i j = _
      rw [hrun.1 (r + 1) i j hi, hmsg]
    · have hd := hrun.2 (r + 1) i j hi hj m hm
      refine derivable_replace ?_ hd
      rintro x ⟨r0, hr0, k, hk, l, hl⟩
      rcases r0 with _ | r0
      · right
        rw [hrun.1 0 k l hk] at hl
        unfold honestMsg at hl
        rw [viewAt_zero] at hl
        simp only [bbProt] at hl
        split_ifs at hl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hl
          split_ifs at hl <;> simp at hl
          exact ⟨_, hl.symm⟩
        · simp at hl
      · left
        exact ⟨r0, by omega, k, hk, l, hl⟩
  have hOut : ∀ j o, Outputs (bbProt P) s tr j o → Outputs P s' tr' j o := by
    rintro j o ⟨r, hr, hmin⟩
    rcases r with _ | r
    · rw [hdec0] at hr; simp at hr
    · refine ⟨r, by rw [← hdec]; exact hr, fun r' hr' => ?_⟩
      rw [← hdec]; exact hmin (r' + 1) (by omega)
  obtain ⟨hT, hA, hV⟩ := hP vk hvk bv F hF session κ henc tr' hrun'
  refine ⟨fun j hj => ?_, fun j k hj hk o o' ho ho' => hA j k hj hk o o' (hOut j o ho) (hOut k o' ho'),
    fun hS j hj o ho => hV c ?_ j hj o (hOut j o ho)⟩
  · obtain ⟨r, hr, hsome⟩ := hT j hj
    exact ⟨r + 1, by omega, by rw [hdec]; exact hsome⟩
  · intro i hi
    by_cases hiS : i = S
    · simp [bv, hiS]
    · have h0 := hrun.1 0 S i hS
      unfold honestMsg at h0
      rw [viewAt_zero] at h0
      simp only [bbProt] at h0
      have hc : (s.init S).sender = some (s.init S).self := by simp [s, Setup.init, bbSetup]
      rw [if_pos hc] at h0
      have hn : (s.init S).n = n := rfl
      rw [hn, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos i.isLt] at h0
      have hin : (s.init S).input = some c := by simp [s, Setup.init, bbSetup]
      simp only [bv, hiS, if_false, h0, hin]
      cases c <;> simp [bitOf, bitN, Expr.eval]
