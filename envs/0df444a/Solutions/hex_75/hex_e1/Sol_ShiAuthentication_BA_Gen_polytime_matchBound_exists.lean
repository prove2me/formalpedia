-- Prove2me | solution 1 for ShiAuthentication.BA.Gen.polytime_matchBound_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:24:59.340046+00:00
-- url     : https://prove2.me/submissions/5a120049-6a94-4877-84ca-b8d005d1806e

import Definitions.hex_a7.hex_a6.Def_ShiAuthentication_BA_PolyB
import Definitions.hex_9c.hex_c0.Def_ShiAuthentication_BA_PolyM
import Definitions.hex_4d.hex_3c.Def_ShiAuthentication_BA_PolyMML
import Definitions.hex_56.hex_a0.Def_ShiAuthentication_BA_PolyScan
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2

set_option autoImplicit false



namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA
open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBits)

def dec_U (w : List Bool) : ℕ × List Bool := (w.idxOf false, w.drop (w.idxOf false + 1))

def dec_N (w : List Bool) : ℕ × List Bool :=
  (Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.unframe w), Turing.MultiTapeTM.dropFrame w)

def dec_P (w : List Bool) : (ℕ × ℕ) × List Bool :=
  (((dec_N w).1, (dec_N (dec_N w).2).1), (dec_N (dec_N w).2).2)

def dec_lstep {π X : Type} (pe : π → List Bool → X × List Bool) (p : π)
    (s : List Bool × List X × Bool) : List Bool × List X × Bool :=
  if s.2.2 then s
  else if s.1.headD false then ((pe p s.1.tail).2, (s.2.1 ++ [(pe p s.1.tail).1], false))
  else (s.1.drop 1, (s.2.1, true))

def dec_list {π X : Type} (pe : π → List Bool → X × List Bool) (p : π) (w : List Bool) :
    List X × List Bool :=
  (((dec_lstep pe p)^[w.length + 1] (w, ([], false))).2.1,
    ((dec_lstep pe p)^[w.length + 1] (w, ([], false))).1)

def dec_OB (w : List Bool) : Option Bool × List Bool :=
  if w.headD false then (some (w.tail.headD false), w.drop 2) else (none, w.drop 1)

def dec_ON (w : List Bool) : Option ℕ × List Bool :=
  if w.headD false then (some (dec_N w.tail).1, (dec_N w.tail).2) else (none, w.drop 1)

def dec_T (w : List Bool) : List (ℕ × ℕ) × List Bool := dec_list (fun (_ : Bool) => dec_P) false w

def dec_OG (w : List Bool) : Option (List (ℕ × ℕ)) × List Bool :=
  if w.headD false then (some (dec_T w.tail).1, (dec_T w.tail).2) else (none, w.drop 1)

def dec_E (sc : List Bool → ℕ) (fl : ℕ) (w : List Bool) : Option (List Bool) × List Bool :=
  if w.headD false then
    (some (w.tail.take (min (sc w.tail) (fl + 1))), w.tail.drop (min (sc w.tail) (fl + 1)))
  else (none, w.drop 1)

def dec_R (sc : List Bool → ℕ) (fl : ℕ) (w : List Bool) : Row × List Bool :=
  dec_list (dec_E sc) fl w

def dec_LT (w : List Bool) : LT × List Bool :=
  ((((dec_U w).1, (dec_U (dec_U w).2).1, (dec_U (dec_U (dec_U w).2).2).1,
    (dec_N (dec_U (dec_U (dec_U w).2).2).2).1,
    (dec_N (dec_N (dec_U (dec_U (dec_U w).2).2).2).2).1,
    (dec_N (dec_N (dec_N (dec_U (dec_U (dec_U w).2).2).2).2).2).1,
    (dec_T (dec_N (dec_N (dec_N (dec_U (dec_U (dec_U w).2).2).2).2).2).2).1,
    (dec_OB (dec_T (dec_N (dec_N (dec_N (dec_U (dec_U (dec_U w).2).2).2).2).2).2).2).1,
    (dec_ON (dec_OB (dec_T (dec_N (dec_N (dec_N (dec_U (dec_U (dec_U w).2).2).2).2).2).2).2).2).1,
    (dec_OG (dec_ON (dec_OB (dec_T (dec_N (dec_N (dec_N (dec_U (dec_U (dec_U w).2).2).2).2).2).2).2).2).2).1)),
    (dec_OG (dec_ON (dec_OB (dec_T (dec_N (dec_N (dec_N (dec_U (dec_U (dec_U w).2).2).2).2).2).2).2).2).2).2)

def dec_full (sc : List Bool → ℕ) (w : List Bool) : LT × Rows :=
  ((dec_LT w).1, (dec_list (dec_R sc) (flT (dec_LT w).1) (dec_LT w).2).1)

theorem dec_U_idx (k : ℕ) (r : List Bool) : (List.replicate k true ++ false :: r).idxOf false = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by decide), ih]

theorem dec_U_spec (k : ℕ) (r : List Bool) : dec_U (encUnary k ++ r) = (k, r) := by
  have e : encUnary k ++ r = List.replicate k true ++ false :: r := by simp [encUnary]
  simp only [dec_U, e, dec_U_idx]
  simp [List.drop_append]

theorem dec_encNat_eq (k : ℕ) : encNat k = Turing.MultiTapeTM.frame (Nat.bits k) := rfl

theorem dec_N_spec (k : ℕ) (r : List Bool) : dec_N (encNat k ++ r) = (k, r) := by
  simp only [dec_N, dec_encNat_eq, Turing.MultiTapeTM.unframe_frame_append,
    Turing.MultiTapeTM.dropFrame_frame_append, Turing.MultiTapeTM.ofBits, Nat.foldr_bit_bits]

theorem dec_P_spec (p : ℕ × ℕ) (r : List Bool) : dec_P (encPair p ++ r) = (p, r) := by
  simp [dec_P, encPair, List.append_assoc, dec_N_spec]

theorem dec_lstep_done {π X : Type} (pe : π → List Bool → X × List Bool) (p : π)
    (s : List Bool × List X) (k : ℕ) :
    (dec_lstep pe p)^[k] (s.1, (s.2, true)) = (s.1, (s.2, true)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, show dec_lstep pe p (s.1, (s.2, true)) =
      (s.1, (s.2, true)) by simp [dec_lstep], ih]

theorem dec_lstep_run {π X Y : Type} (pe : π → List Bool → X × List Bool) (p : π)
    (e : Y → List Bool) (g : Y → X) (l : List Y) (r : List Bool)
    (he : ∀ a ∈ l, ∀ r', pe p (e a ++ r') = (g a, r')) (acc : List X) :
    (dec_lstep pe p)^[l.length + 1] (l.flatMap (fun a => true :: e a) ++ false :: r, (acc, false)) =
      (r, (acc ++ l.map g, true)) := by
  induction l generalizing acc with
  | nil => simp [dec_lstep]
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : dec_lstep pe p ((a :: l).flatMap (fun a => true :: e a) ++ false :: r, (acc, false)) =
        (l.flatMap (fun a => true :: e a) ++ false :: r, (acc ++ [g a], false)) := by
      have := he a (by simp) (l.flatMap (fun a => true :: e a) ++ false :: r)
      simp [dec_lstep, List.append_assoc, this]
    rw [h1, ih (fun b hb => he b (by simp [hb])) (acc ++ [g a])]
    simp

theorem dec_list_spec {π X Y : Type} (pe : π → List Bool → X × List Bool) (p : π)
    (e : Y → List Bool) (g : Y → X) (l : List Y) (r : List Bool)
    (he : ∀ a ∈ l, ∀ r', pe p (e a ++ r') = (g a, r')) :
    dec_list pe p (l.flatMap (fun a => true :: e a) ++ false :: r) = (l.map g, r) := by
  have hlen : l.length + 1 ≤ (l.flatMap (fun a => true :: e a) ++ false :: r).length + 1 := by
    have : l.length ≤ (l.flatMap (fun a => true :: e a)).length := by
      rw [List.length_flatMap]
      calc l.length = (l.map (fun _ => 1)).sum := by simp
        _ ≤ _ := List.sum_le_sum (fun a _ => by simp)
    simp; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlen
  simp only [dec_list]
  rw [hd, add_comm (l.length + 1) d, Function.iterate_add_apply,
    dec_lstep_run pe p e g l r he [], dec_lstep_done pe p (r, [] ++ l.map g) d]
  simp

theorem dec_list_spec' {π X Y : Type} (pe : π → List Bool → X × List Bool) (p : π)
    (e : Y → List Bool) (g : Y → X) (l : List Y) (r : List Bool)
    (he : ∀ a ∈ l, ∀ r', pe p (e a ++ r') = (g a, r')) :
    dec_list pe p (encList e l ++ r) = (l.map g, r) := by
  have := dec_list_spec pe p e g l r he
  simpa [encList, List.append_assoc] using this

theorem dec_T_spec (l : List (ℕ × ℕ)) (r : List Bool) : dec_T (encList encPair l ++ r) = (l, r) := by
  have := dec_list_spec' (fun (_ : Bool) => dec_P) false encPair id l r
    (fun a _ r' => by simp [dec_P_spec])
  simpa [dec_T] using this

theorem dec_OB_spec (o : Option Bool) (r : List Bool) :
    dec_OB (encOption (fun b => [b]) o ++ r) = (o, r) := by
  cases o <;> simp [dec_OB, encOption]

theorem dec_ON_spec (o : Option ℕ) (r : List Bool) :
    dec_ON (encOption encNat o ++ r) = (o, r) := by
  cases o <;> simp [dec_ON, encOption, dec_N_spec]

theorem dec_OG_spec (o : Option (List (ℕ × ℕ))) (r : List Bool) :
    dec_OG (encOption (encList encPair) o ++ r) = (o, r) := by
  cases o <;> simp [dec_OG, encOption, dec_T_spec]

theorem dec_LT_spec (I : LocalInit) (r : List Bool) : dec_LT (encInit I ++ r) = (liT I, r) := by
  simp only [encInit, List.append_assoc, dec_LT, dec_U_spec, dec_N_spec, dec_T_spec, dec_OB_spec,
    dec_ON_spec, dec_OG_spec, liT]

theorem dec_nat_pf {k k' : ℕ} {u v : List Bool} (h : encNat k ++ u = encNat k' ++ v) :
    k = k' ∧ u = v := by
  rw [dec_encNat_eq, dec_encNat_eq] at h
  have h2 := Turing.MultiTapeTM.frame_append_inj h
  exact ⟨Turing.MultiTapeTM.encNat.injective (by simpa using h2.1), h2.2⟩

theorem dec_encMsg_pf (a : Msg) : ∀ (b : Msg) (u v : List Bool),
    encMsg a ++ u = encMsg b ++ v → a = b ∧ u = v := by
  induction a with
  | num k =>
    intro b u v h
    cases b <;> simp only [encMsg, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, false_and, and_false, reduceCtorEq] at h
    · have := dec_nat_pf (by simpa using h)
      exact ⟨by rw [this.1], this.2⟩
  | key k =>
    intro b u v h
    cases b <;> simp only [encMsg, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, false_and, and_false, reduceCtorEq] at h
    · have := dec_nat_pf (by simpa using h)
      exact ⟨by rw [this.1], this.2⟩
  | sig k m ih =>
    intro b u v h
    cases b <;> simp only [encMsg, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, false_and, and_false, reduceCtorEq] at h
    · rename_i k' m'
      have h1 := dec_nat_pf (by simpa using h)
      have h2 := ih m' u v h1.2
      exact ⟨by rw [h1.1, h2.1], h2.2⟩
  | nil =>
    intro b u v h
    cases b <;> simp only [encMsg, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, false_and, and_false, reduceCtorEq] at h
    · exact ⟨rfl, by simpa using h⟩
  | cons a1 a2 ih1 ih2 =>
    intro b u v h
    cases b <;> simp only [encMsg, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, false_and, and_false, reduceCtorEq] at h
    · rename_i b1 b2
      have h1 := ih1 b1 _ _ (by simpa using h)
      have h2 := ih2 b2 u v h1.2
      exact ⟨by rw [h1.1, h2.1], h2.2⟩

theorem dec_take_ne (m m' : Msg) (s : ℕ) (hs : s < (encMsg m).length)
    (h : (encMsg m).take s = encMsg m') : False := by
  have e : encMsg m' ++ (encMsg m).drop s = encMsg m ++ [] := by
    rw [← h, List.take_append_drop, List.append_nil]
  have := (dec_encMsg_pf m' m _ _ e).2
  have hl := congrArg List.length this
  simp at hl
  omega

theorem dec_E_spec (sc : List Bool → ℕ) (hsc : ScanSpec sc) (fl : ℕ) (o : Option Msg)
    (r : List Bool) :
    dec_E sc fl (ShiAuthentication.BA.encOption (fun m => (encMsg m).take (fl + 1)) o ++ r) =
      (o.map (fun m => (encMsg m).take (fl + 1)), r) := by
  cases o with
  | none => simp [dec_E, ShiAuthentication.BA.encOption]
  | some m =>
    simp only [dec_E, ShiAuthentication.BA.encOption, List.cons_append, List.headD_cons,
      if_true, List.tail_cons, Option.map_some]
    have key : min (sc ((encMsg m).take (fl + 1) ++ r)) (fl + 1) =
        ((encMsg m).take (fl + 1)).length := by
      by_cases hle : (encMsg m).length ≤ fl + 1
      · rw [List.take_of_length_le hle, hsc.1 m r]
        omega
      · push Not at hle
        rw [List.length_take, min_eq_left (le_of_lt hle)]
        have hlt : (fl + 1) ≤ sc ((encMsg m).take (fl + 1) ++ r) := by
          by_contra hc
          push Not at hc
          have hlen : ((encMsg m).take (fl + 1) ++ r).length = fl + 1 + r.length := by
            simp; omega
          obtain ⟨m', hm'⟩ := hsc.2 _ (by rw [hlen]; omega)
          rw [List.take_append_of_le_length (by simp; omega), List.take_take,
            min_eq_left (by omega)] at hm'
          exact dec_take_ne m m' _ (by omega) hm'
        omega
    rw [key, List.take_left, List.drop_left]

theorem dec_full_spec (sc : List Bool → ℕ) (hsc : ScanSpec sc) (x : LocalInit × View) :
    dec_full sc (encLocalInput x) = toD x := by
  have h1 := dec_LT_spec x.1 (ShiAuthentication.BA.encList (fun row =>
    ShiAuthentication.BA.encList (ShiAuthentication.BA.encOption (packetPrefix x.1))
      ((List.range (resourceChannels x.1)).map (fun j => row.getD j none)))
    (x.2.take (resourceHorizon x.1)))
  simp only [encLocalInput, dec_full]
  rw [h1]
  have hfl : flT (liT x.1) = forwardLimit x.1 := rfl
  simp only [hfl]
  rw [← List.append_nil (ShiAuthentication.BA.encList _ _)]
  rw [dec_list_spec' (dec_R sc) (forwardLimit x.1) _
    (fun row => ((List.range (resourceChannels x.1)).map (fun j => row.getD j none)).map
      (Option.map (packetPrefix x.1))) _ []]
  · simp [toD, List.map_map, Function.comp_def]
  · intro row _ r'
    simp only [dec_R]
    exact dec_list_spec' (dec_E sc) (forwardLimit x.1) _ _ _ r'
      (fun o _ r'' => dec_E_spec sc hsc (forwardLimit x.1) o r'')

open Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem dec_U_poly : ComputableTidilyInPolyTime dec_U encBits
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBits) := by
  have hidx : ComputableTidilyInPolyTime (fun w : List Bool => w.idxOf false) encBits
      Turing.MultiTapeTM.encUnary :=
    idxOfWithInput (encA := Turing.MultiTapeTM.encBool) bitsToList (const false)
  unfold dec_U
  fun_prop

theorem dec_N_poly : ComputableTidilyInPolyTime dec_N encBits
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat encBits) := by
  unfold dec_N
  exact (bitsToNat.comp unframe).prod dropFrame

@[fun_prop] theorem dec_N_poly' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool}
    (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => dec_N (x a)) encIn
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat encBits) := dec_N_poly.comp hx

theorem dec_P_poly : ComputableTidilyInPolyTime dec_P encBits (Turing.MultiTapeTM.encPair encNN encBits) := by
  unfold dec_P
  fun_prop

@[fun_prop] theorem dec_P_poly' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool}
    (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => dec_P (x a)) encIn
      (Turing.MultiTapeTM.encPair encNN encBits) := dec_P_poly.comp hx

section ListPoly
variable {π X : Type} {encP : π ↪ List Bool} {encX : X ↪ List Bool}

theorem dec_encList_append (a b : List X) :
    (Turing.MultiTapeTM.encList encX (a ++ b)).length =
      (Turing.MultiTapeTM.encList encX a).length + (Turing.MultiTapeTM.encList encX b).length := by
  induction a with
  | nil => simp
  | cons x a ih => simp [Turing.MultiTapeTM.encList_cons, ih]; omega

theorem dec_encList_single (x : X) :
    (Turing.MultiTapeTM.encList encX [x]).length = 2 * (encX x).length + 1 := by
  simp [Turing.MultiTapeTM.encList_cons, Turing.MultiTapeTM.length_frame]

theorem dec_lstep_phi (pe : π → List Bool → X × List Bool) (A : ℕ)
    (hsz : ∀ p w, 2 * (encX (pe p w).1).length + 1 + A * (pe p w).2.length ≤ A * (w.length + 1))
    (p : π) (s : List Bool × List X × Bool) :
    A * (dec_lstep pe p s).1.length + (Turing.MultiTapeTM.encList encX (dec_lstep pe p s).2.1).length ≤
      A * s.1.length + (Turing.MultiTapeTM.encList encX s.2.1).length := by
  obtain ⟨w, acc, d⟩ := s
  cases d
  · cases w with
    | nil => simp [dec_lstep]
    | cons b r =>
      cases b
      · simp only [dec_lstep, Bool.false_eq_true, if_false, List.headD_cons, List.drop_one,
          List.tail_cons, List.length_cons]
        have : A * r.length ≤ A * (r.length + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · simp only [dec_lstep, Bool.false_eq_true, if_false, List.headD_cons, if_true,
          List.tail_cons, List.length_cons]
        rw [dec_encList_append, dec_encList_single]
        have := hsz p r
        omega
  · simp [dec_lstep]

theorem dec_list_inv (pe : π → List Bool → X × List Bool) (A : ℕ)
    (hsz : ∀ p w, 2 * (encX (pe p w).1).length + 1 + A * (pe p w).2.length ≤ A * (w.length + 1))
    (p : π) (w : List Bool) (i : ℕ) :
    A * ((dec_lstep pe p)^[i] (w, ([], false))).1.length +
      (Turing.MultiTapeTM.encList encX ((dec_lstep pe p)^[i] (w, ([], false))).2.1).length ≤
      A * w.length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (dec_lstep_phi pe A hsz p _).trans ih

theorem dec_list_size (pe : π → List Bool → X × List Bool) (A : ℕ)
    (hsz : ∀ p w, 2 * (encX (pe p w).1).length + 1 + A * (pe p w).2.length ≤ A * (w.length + 1))
    (p : π) (w : List Bool) :
    (Turing.MultiTapeTM.encList encX (dec_list pe p w).1).length + A * (dec_list pe p w).2.length ≤
      A * w.length := by
  have := dec_list_inv pe A hsz p w (w.length + 1)
  simp only [dec_list]
  omega

theorem dec_list_poly (pe : π → List Bool → X × List Bool)
    (hpe : ComputableTidilyInPolyTime (fun q : π × List Bool => pe q.1 q.2)
      (Turing.MultiTapeTM.encPair encP encBits) (Turing.MultiTapeTM.encPair encX encBits))
    (A : ℕ) (hA : 1 ≤ A)
    (hsz : ∀ p w, 2 * (encX (pe p w).1).length + 1 + A * (pe p w).2.length ≤ A * (w.length + 1)) :
    ComputableTidilyInPolyTime (fun q : π × List Bool => dec_list pe q.1 q.2)
      (Turing.MultiTapeTM.encPair encP encBits)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encX) encBits) := by
  have hpe' : ∀ {γ : Type} {encIn : γ ↪ List Bool} {p : γ → π} {w : γ → List Bool},
      ComputableTidilyInPolyTime p encIn encP → ComputableTidilyInPolyTime w encIn encBits →
      ComputableTidilyInPolyTime (fun a => pe (p a) (w a)) encIn
        (Turing.MultiTapeTM.encPair encX encBits) :=
    fun hp hw => hpe.comp (hp.prod hw)
  have hstep : ComputableTidilyInPolyTime
      (fun q : π × (List Bool × List X × Bool) => dec_lstep pe q.1 q.2)
      (Turing.MultiTapeTM.encPair encP
        (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair
          (Turing.MultiTapeTM.encList encX) Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair
          (Turing.MultiTapeTM.encList encX) Turing.MultiTapeTM.encBool)) := by
    unfold dec_lstep
    fun_prop
  have hbound : Turing.MultiTapeTM.PolyBounded
      (fun q : π × List Bool => (Turing.MultiTapeTM.encPair encP encBits q).length)
      (fun q => (2 + 2 * A) * (Turing.MultiTapeTM.encPair encP encBits q).length + 3) :=
    ((Turing.MultiTapeTM.PolyBounded.const _).mul Turing.MultiTapeTM.PolyBounded.self).add
      (Turing.MultiTapeTM.PolyBounded.const _)
  have hit := iterateWith (par := fun q : π × List Bool => q.1)
    (count := fun q => q.2.length + 1) (init := fun q => (q.2, (([] : List X), false)))
    (step := dec_lstep pe) (fst _ _) (by fun_prop) (by fun_prop) hstep hbound
    (fun q i _ => by
      have inv := dec_list_inv pe A hsz q.1 q.2 i
      generalize (dec_lstep pe q.1)^[i] (q.2, ([], false)) = st at inv ⊢
      have hL : q.2.length ≤ (Turing.MultiTapeTM.encPair encP encBits q).length := by
        simp [Turing.MultiTapeTM.encPair_apply]
      have h1 : st.1.length ≤ q.2.length :=
        Nat.le_of_mul_le_mul_left (by omega : A * st.1.length ≤ A * q.2.length) hA
      have h2 : (Turing.MultiTapeTM.encList encX st.2.1).length ≤ A * q.2.length := by omega
      have h3 : A * q.2.length ≤ A * (Turing.MultiTapeTM.encPair encP encBits q).length :=
        Nat.mul_le_mul_left _ hL
      simp only [Turing.MultiTapeTM.encPair_apply, List.length_append,
        Turing.MultiTapeTM.length_frame, encBits, Function.Embedding.refl_apply,
        Turing.MultiTapeTM.encBool_apply, List.length_singleton]
      generalize (Turing.MultiTapeTM.encPair encP encBits q).length = L at hL h3 ⊢
      nlinarith)
  exact (fst' (snd' hit)).prod (fst' hit)

end ListPoly

theorem dec_ofBits_lt (u : List Bool) : Turing.MultiTapeTM.ofBits u < 2 ^ u.length := by
  induction u with
  | nil => simp [Turing.MultiTapeTM.ofBits]
  | cons b u ih =>
    simp only [Turing.MultiTapeTM.ofBits, List.foldr_cons, List.length_cons] at ih ⊢
    cases b <;> simp [Nat.bit, pow_succ] <;> omega

theorem dec_bits_ofBits_le (u : List Bool) :
    (Nat.bits (Turing.MultiTapeTM.ofBits u)).length ≤ u.length := by
  rw [Nat.size_eq_bits_len, Nat.size_le]
  exact dec_ofBits_lt u

theorem dec_unframe_size (w : List Bool) :
    2 * (Turing.MultiTapeTM.unframe w).length + (Turing.MultiTapeTM.dropFrame w).length ≤ w.length := by
  induction w using Turing.MultiTapeTM.unframe.induct with
  | case1 b v ih =>
    simp only [Turing.MultiTapeTM.unframe, Turing.MultiTapeTM.dropFrame, List.length_cons]
    omega
  | case2 v hv =>
    rcases v with _ | ⟨_ | _, _ | ⟨_, _⟩⟩ <;>
      simp_all [Turing.MultiTapeTM.unframe, Turing.MultiTapeTM.dropFrame]

theorem dec_N_size (w : List Bool) :
    2 * (Turing.MultiTapeTM.encNat (dec_N w).1).length + (dec_N w).2.length ≤ w.length := by
  have h1 := dec_bits_ofBits_le (Turing.MultiTapeTM.unframe w)
  have h2 := dec_unframe_size w
  simp only [dec_N, Turing.MultiTapeTM.encNat_apply]
  omega

theorem dec_P_size (w : List Bool) :
    2 * (encNN (dec_P w).1).length + 1 + 3 * (dec_P w).2.length ≤ 3 * (w.length + 1) := by
  have h1 := dec_N_size w
  have h2 := dec_N_size (dec_N w).2
  simp only [dec_P, encNN, Turing.MultiTapeTM.encPair_apply, List.length_append,
    Turing.MultiTapeTM.length_frame]
  omega

@[fun_prop] theorem dec_U_poly' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool}
    (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => dec_U (x a)) encIn
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBits) := dec_U_poly.comp hx

theorem dec_T_poly : ComputableTidilyInPolyTime dec_T encBits
    (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encNN) encBits) := by
  have hP : ComputableTidilyInPolyTime (fun q : Bool × List Bool => dec_P q.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBool encBits)
      (Turing.MultiTapeTM.encPair encNN encBits) := by fun_prop
  have h := dec_list_poly (π := Bool) (X := ℕ × ℕ) (encP := Turing.MultiTapeTM.encBool)
    (encX := encNN) (fun (_ : Bool) => dec_P) hP 3 (by omega) (fun _ w => dec_P_size w)
  have hc : ComputableTidilyInPolyTime (fun w : List Bool => ((false, w) : Bool × List Bool)) encBits
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBool encBits) := by fun_prop
  have h3 := h.comp hc
  have e : dec_T = fun w : List Bool =>
      (fun q : Bool × List Bool => dec_list (fun (_ : Bool) => dec_P) q.1 q.2) ((false, w)) := by
    funext w; rfl
  rw [e]; exact h3

@[fun_prop] theorem dec_T_poly' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool}
    (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => dec_T (x a)) encIn
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encNN) encBits) := dec_T_poly.comp hx

@[fun_prop] theorem dec_T_poly1 {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool}
    (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_T (x a)).1) encIn
      (Turing.MultiTapeTM.encList encNN) := fst' (dec_T_poly.comp hx)

@[fun_prop] theorem dec_T_poly2 {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool}
    (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_T (x a)).2) encIn encBits :=
  snd' (dec_T_poly.comp hx)

theorem dec_OB_poly : ComputableTidilyInPolyTime dec_OB encBits
    (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBool) encBits) := by
  unfold dec_OB
  fun_prop

theorem dec_ON_poly : ComputableTidilyInPolyTime dec_ON encBits
    (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encNat) encBits) := by
  unfold dec_ON
  fun_prop

theorem dec_OG_poly : ComputableTidilyInPolyTime dec_OG encBits
    (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encList encNN))
      encBits) := by
  unfold dec_OG
  fun_prop

section Proj
variable {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool}

@[fun_prop] theorem dec_U_p1 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_U (x a)).1) encIn Turing.MultiTapeTM.encUnary :=
  fst' (dec_U_poly.comp hx)
@[fun_prop] theorem dec_U_p2 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_U (x a)).2) encIn encBits :=
  snd' (dec_U_poly.comp hx)
@[fun_prop] theorem dec_N_p1 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_N (x a)).1) encIn Turing.MultiTapeTM.encNat :=
  fst' (dec_N_poly.comp hx)
@[fun_prop] theorem dec_N_p2 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_N (x a)).2) encIn encBits :=
  snd' (dec_N_poly.comp hx)
@[fun_prop] theorem dec_OB_p1 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_OB (x a)).1) encIn
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBool) :=
  fst' (dec_OB_poly.comp hx)
@[fun_prop] theorem dec_OB_p2 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_OB (x a)).2) encIn encBits :=
  snd' (dec_OB_poly.comp hx)
@[fun_prop] theorem dec_ON_p1 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_ON (x a)).1) encIn
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encNat) :=
  fst' (dec_ON_poly.comp hx)
@[fun_prop] theorem dec_ON_p2 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_ON (x a)).2) encIn encBits :=
  snd' (dec_ON_poly.comp hx)
@[fun_prop] theorem dec_OG_p1 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_OG (x a)).1) encIn
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encList encNN)) :=
  fst' (dec_OG_poly.comp hx)
@[fun_prop] theorem dec_OG_p2 (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => (dec_OG (x a)).2) encIn encBits :=
  snd' (dec_OG_poly.comp hx)

end Proj

theorem dec_LT_poly : ComputableTidilyInPolyTime dec_LT encBits
    (Turing.MultiTapeTM.encPair encLT encBits) := by
  have h0 : ComputableTidilyInPolyTime (fun w : List Bool => w) encBits encBits := id'
  have h1 := dec_U_p2 h0
  have h2 := dec_U_p2 h1
  have h3 := dec_U_p2 h2
  have h4 := dec_N_p2 h3
  have h5 := dec_N_p2 h4
  have h6 := dec_N_p2 h5
  have h7 := dec_T_poly2 h6
  have h8 := dec_OB_p2 h7
  have h9 := dec_ON_p2 h8
  unfold dec_LT
  exact ((dec_U_p1 h0).prod ((dec_U_p1 h1).prod ((dec_U_p1 h2).prod ((dec_N_p1 h3).prod
    ((dec_N_p1 h4).prod ((dec_N_p1 h5).prod ((dec_T_poly1 h6).prod ((dec_OB_p1 h7).prod
      ((dec_ON_p1 h8).prod (dec_OG_p1 h9)))))))))).prod (dec_OG_p2 h9)

theorem dec_E_poly (sc : List Bool → ℕ)
    (hscp : ComputableTidilyInPolyTime sc encBits Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun q : ℕ × List Bool => dec_E sc q.1 q.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBits)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encOption encBits) encBits) := by
  have hsc' : ∀ {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool},
      ComputableTidilyInPolyTime x encIn encBits →
      ComputableTidilyInPolyTime (fun a => sc (x a)) encIn Turing.MultiTapeTM.encUnary :=
    fun hx => hscp.comp hx
  unfold dec_E
  fun_prop

theorem dec_E_size (sc : List Bool → ℕ) (fl : ℕ) (w : List Bool) :
    2 * (Turing.MultiTapeTM.encOption encBits (dec_E sc fl w).1).length + 1 +
      2 * (dec_E sc fl w).2.length ≤ 2 * (w.length + 1) := by
  rcases w with _ | ⟨b, t⟩
  · simp [dec_E, Turing.MultiTapeTM.encOption_none]
  · cases b
    · simp [dec_E, Turing.MultiTapeTM.encOption_none]
      omega
    · simp [dec_E, Turing.MultiTapeTM.encOption_some]
      omega

theorem dec_R_poly (sc : List Bool → ℕ)
    (hscp : ComputableTidilyInPolyTime sc encBits Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun q : ℕ × List Bool => dec_R sc q.1 q.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBits)
      (Turing.MultiTapeTM.encPair encRow encBits) :=
  dec_list_poly (π := ℕ) (encP := Turing.MultiTapeTM.encUnary)
    (encX := Turing.MultiTapeTM.encOption encBits) (dec_E sc) (dec_E_poly sc hscp) 2 (by omega)
    (fun p w => dec_E_size sc p w)

theorem dec_R_size (sc : List Bool → ℕ) (fl : ℕ) (w : List Bool) :
    2 * (encRow (dec_R sc fl w).1).length + 1 + 5 * (dec_R sc fl w).2.length ≤
      5 * (w.length + 1) := by
  have h := dec_list_size (encX := Turing.MultiTapeTM.encOption encBits) (dec_E sc) 2
    (fun p w => dec_E_size sc p w) fl w
  simp only [dec_R, encRow]
  omega

theorem dec_full_poly (sc : List Bool → ℕ)
    (hscp : ComputableTidilyInPolyTime sc encBits Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (dec_full sc) encBits encD := by
  have hO := dec_list_poly (π := ℕ) (X := Row) (encP := Turing.MultiTapeTM.encUnary)
    (encX := encRow) (dec_R sc) (dec_R_poly sc hscp) 5 (by omega) (fun p w => dec_R_size sc p w)
  have hin : ComputableTidilyInPolyTime (fun w => (flT (dec_LT w).1, (dec_LT w).2)) encBits
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBits) :=
    (flT_poly.comp (fst' dec_LT_poly)).prod (snd' dec_LT_poly)
  have h := (fst' dec_LT_poly).prod (fst' (hO.comp hin))
  have e : dec_full sc = fun w => ((dec_LT w).1,
      ((fun q : ℕ × List Bool => dec_list (dec_R sc) q.1 q.2) (flT (dec_LT w).1, (dec_LT w).2)).1) := by
    funext w; rfl
  rw [e]; exact h

theorem dec_exists (sc : List Bool → ℕ) (hsc : ScanSpec sc)
    (hscp : ComputableTidilyInPolyTime sc encBits Turing.MultiTapeTM.encUnary) :
    ∃ dec : List Bool → LT × Rows, ComputableTidilyInPolyTime dec encBits encD ∧
      ∀ x : LocalInit × View, dec (encLocalInput x) = toD x :=
  ⟨dec_full sc, dec_full_poly sc hscp, dec_full_spec sc hsc⟩

end ShiAuthentication.BA.Poly



namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA
open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBool encBits)

section TopDefs

variable (cf : LT × ℕ × ℕ × ℕ × Bool × Row × Row → Option Bool)
  (sd : LT × ℕ × ℕ × ℕ × Bool × Row × ℕ → List (Option (List Bool)))

def top_row (d : LT × Rows) (r : ℕ) : Row := d.2.getD r []

def top_gf (d : LT × Rows) (j : ℕ) (x : Bool) : Bool × Bool :=
  ((cf (d.1, 2, j, 0, x, top_row d (5 * j), top_row d (5 * j + 1))).getD false,
    decide (cf (d.1, 2, j, 0, x, top_row d (5 * j), top_row d (5 * j + 1)) = some false))

def top_gr (d : LT × Rows) (j : ℕ) (x : Bool) : Bool × Bool :=
  ((cf (d.1, 2, j, 1, (top_gf cf d j x).1, top_row d (5 * j + 2), top_row d (5 * j + 3))).getD true,
    (top_gf cf d j x).2 ||
      decide (cf (d.1, 2, j, 1, (top_gf cf d j x).1, top_row d (5 * j + 2), top_row d (5 * j + 3))
        = some true))

def top_king (c : Option (List Bool)) : Bool := decide (c = some (encMsg (Msg.num 1)))

def top_step (d : LT × Rows) (x : Bool) (j : ℕ) : Bool :=
  if (top_gr cf d j x).2 then (top_gr cf d j x).1
  else if d.1.2.2.2.2.1 = j then (top_gr cf d j x).1
  else top_king ((top_row d (5 * j + 4)).getD j none)

def top_bit (d : LT × Rows) (j : ℕ) : Bool :=
  (List.range j).foldl (top_step cf d) (d.1.2.2.2.2.2.2.2.1.getD false)

def top_kmsg (b : Bool) : List Bool := encMsg (Msg.num (bitNum b))

def top_sends (d : LT × Rows) : List (Option (List Bool)) :=
  if d.2.length < 5 * (d.1.2.1 + 1) then
    if d.2.length % 5 < 2 then
      sd (d.1, 2, d.2.length / 5, 0, top_bit cf d (d.2.length / 5),
        top_row d (5 * (d.2.length / 5)), d.2.length % 5)
    else if d.2.length % 5 < 4 then
      sd (d.1, 2, d.2.length / 5, 1, (top_gf cf d (d.2.length / 5) (top_bit cf d (d.2.length / 5))).1,
        top_row d (5 * (d.2.length / 5) + 2), d.2.length % 5 - 2)
    else if d.1.2.2.2.2.1 = d.2.length / 5 then
      List.replicate d.1.1
        (some (top_kmsg (top_gr cf d (d.2.length / 5) (top_bit cf d (d.2.length / 5))).1))
    else []
  else []

def top_dec (d : LT × Rows) : Option Bool :=
  if 5 * (d.1.2.1 + 1) ≤ d.2.length then some (top_bit cf d (d.1.2.1 + 1)) else none

def top_optBits : Option (List Bool) → List Bool
  | none => [false]
  | some w => true :: w

def top_decBits : Option Bool → List Bool
  | none => [false]
  | some b => [true, b]

def top_comp (d : LT × Rows) : List Bool :=
  (top_sends cf sd d).flatMap (fun c => true :: top_optBits c) ++
    ([false] ++ top_decBits (top_dec cf d))

end TopDefs

theorem top_len (I : LocalInit) (v : View) :
    (toD (I, v)).2.length = min v.length (5 * (I.t + 1)) := by
  simp [toD, resourceHorizon, Nat.min_comm]

theorem top_rowAt (I : LocalInit) (v : View) (r k : ℕ) (hr : r < 5 * (I.t + 1))
    (hk : k < resourceChannels I) :
    ((toD (I, v)).2.getD r []).getD k none = ((v.getD r []).getD k none).map (packetPrefix I) := by
  simp only [toD, resourceHorizon, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
    hr, if_true]
  rcases h : v[r]? with _ | row
  · simp
  · simp [List.getElem?_range hk]

theorem top_rowRel (I : LocalInit) (v : View) (r : ℕ) (hr : r < 5 * (I.t + 1)) :
    RowRel I (top_row (toD (I, v)) r) (v.getD r []) := by
  intro j hj
  exact top_rowAt I v r j hr (by simp [resourceChannels]; omega)

section Corr

variable (cf : LT × ℕ × ℕ × ℕ × Bool × Row × Row → Option Bool) (hcf : ConfirmSpec cf)
  (sd : LT × ℕ × ℕ × ℕ × Bool × Row × ℕ → List (Option (List Bool))) (hsd : SendSpec sd)

include hcf in
theorem top_gf_eq (I : LocalInit) (v : View) (j : ℕ) (x : Bool) (hj : j ≤ I.t) :
    top_gf cf (toD (I, v)) j x = Gen.gbaFirst FracMatch.fracMM I 2 j x v (5 * j) := by
  have h := hcf I 2 j 0 x _ _ _ _ (top_rowRel I v (5 * j) (by omega))
    (top_rowRel I v (5 * j + 1) (by omega))
  simp only [top_gf, Gen.gbaFirst]
  rw [show (toD (I, v)).1 = liT I from rfl, h]

include hcf in
theorem top_gr_eq (I : LocalInit) (v : View) (j : ℕ) (x : Bool) (hj : j ≤ I.t) :
    top_gr cf (toD (I, v)) j x = Gen.gbaResult FracMatch.fracMM I 2 j x v (5 * j) := by
  have hf := top_gf_eq cf hcf I v j x hj
  have h := hcf I 2 j 1 (Gen.gbaFirst FracMatch.fracMM I 2 j x v (5 * j)).1 _ _ _ _
    (top_rowRel I v (5 * j + 2) (by omega)) (top_rowRel I v (5 * j + 3) (by omega))
  simp only [top_gr, Gen.gbaResult]
  rw [hf, show (toD (I, v)).1 = liT I from rfl, h]

theorem top_encMsg_num1 (m : Msg) (h : encMsg m = encMsg (Msg.num 1)) : m = Msg.num 1 := by
  cases m with
  | num k =>
    simp only [encMsg, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    have : Turing.MultiTapeTM.frame (Nat.bits k) = Turing.MultiTapeTM.frame (Nat.bits 1) := h
    have h2 := Turing.MultiTapeTM.frame_injective this
    have h3 : k = 1 := Turing.MultiTapeTM.encNat.injective h2
    rw [h3]
  | key k => simp [encMsg] at h
  | sig k m => simp [encMsg] at h
  | nil => simp [encMsg] at h
  | cons a b => simp [encMsg] at h

theorem top_king_eq (I : LocalInit) (m : Option Msg) :
    top_king (m.map (packetPrefix I)) = kingBit m := by
  have hK : 7 ≤ forwardLimit I + 1 := by
    simp only [forwardLimit, directLimit]
    nlinarith [Nat.zero_le I.n, Nat.zero_le I.κ]
  cases m with
  | none => rfl
  | some m =>
    simp only [Option.map_some, top_king, Option.some.injEq, packetPrefix]
    by_cases hm : m = Msg.num 1
    · subst hm
      have : (encMsg (Msg.num 1)).length = 6 := by decide
      rw [List.take_of_length_le (by omega)]
      simp [kingBit]
    · have hne : ¬ (encMsg m).take (forwardLimit I + 1) = encMsg (Msg.num 1) := by
        intro h
        have hl : (encMsg (Msg.num 1)).length = 6 := by decide
        have hlen := congrArg List.length h
        rw [List.length_take, hl] at hlen
        have : (encMsg m).length ≤ forwardLimit I + 1 := by omega
        rw [List.take_of_length_le this] at h
        exact hm (top_encMsg_num1 m h)
      simp only [hne, decide_false]
      cases m with
      | num k =>
        rcases k with _ | _ | k
        · rfl
        · exact absurd rfl hm
        · rfl
      | _ => rfl

include hcf in
theorem top_bit_eq (I : LocalInit) (v : View) (j : ℕ) (hj : j ≤ I.t + 1) :
    top_bit cf (toD (I, v)) j = Gen.baBit FracMatch.fracMM I v j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih (by omega)
    have hb : top_bit cf (toD (I, v)) (j + 1) = top_step cf (toD (I, v)) (top_bit cf (toD (I, v)) j) j := by
      simp only [top_bit, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hb, ih']
    simp only [top_step, Gen.baBit]
    rw [top_gr_eq cf hcf I v j _ (by omega)]
    have hk := top_rowAt I v (5 * j + 4) j (by omega) (by simp [resourceChannels]; omega)
    simp only [top_row]
    rw [hk, top_king_eq]
    rfl

include hcf hsd in
theorem top_sends_eq (I : LocalInit) (v : View) :
    top_sends cf sd (toD (I, v)) = ((Gen.PiBA FracMatch.fracMM).send I v).map
      (Option.map (fun e => encMsg (Expr.eval I.ownKey v e))) := by
  have hlen := top_len I v
  have ht : (toD (I, v)).1.2.1 = I.t := rfl
  have hl1 : (toD (I, v)).1 = liT I := rfl
  by_cases hL : v.length < 5 * (I.t + 1)
  · have hmin : (toD (I, v)).2.length = v.length := by rw [hlen]; omega
    simp only [Gen.PiBA, top_sends, hmin, ht, hL, if_true]
    have hj : v.length / 5 ≤ I.t := by omega
    have hb := top_bit_eq cf hcf I v (v.length / 5) (by omega)
    by_cases h2 : v.length % 5 < 2
    · simp only [h2, if_true, show v.length % 5 < 4 by omega, Gen.gbaSend]
      rw [hb, hl1, hsd I 2 (v.length / 5) 0 _ _ v (5 * (v.length / 5)) _ h2
        (top_rowRel I v (5 * (v.length / 5)) (by omega))]
    · by_cases h4 : v.length % 5 < 4
      · simp only [h2, h4, if_true, if_false, Gen.gbaSend]
        rw [hb, hl1, top_gf_eq cf hcf I v _ _ hj,
          hsd I 2 (v.length / 5) 1 _ _ v (5 * (v.length / 5) + 2) _ (by omega)
            (top_rowRel I v (5 * (v.length / 5) + 2) (by omega))]
      · simp only [h2, h4, if_false]
        have hs : (toD (I, v)).1.2.2.2.2.1 = I.self := rfl
        rw [hs]
        by_cases hself : I.self = v.length / 5
        · simp only [hself, if_true, List.map_replicate, Option.map_some]
          rw [hb, top_gr_eq cf hcf I v _ _ hj]
          rfl
        · simp only [hself, if_false, List.map_nil]
  · have hmin : ¬ (toD (I, v)).2.length < 5 * ((toD (I, v)).1.2.1 + 1) := by rw [hlen, ht]; omega
    simp only [Gen.PiBA, top_sends, hmin, hL, if_false, List.map_nil]

include hcf in
theorem top_dec_eq (I : LocalInit) (v : View) :
    top_dec cf (toD (I, v)) = (Gen.PiBA FracMatch.fracMM).decide I v := by
  have hlen := top_len I v
  have ht : (toD (I, v)).1.2.1 = I.t := rfl
  simp only [Gen.PiBA, top_dec, ht, hlen]
  by_cases hL : 5 * (I.t + 1) ≤ v.length
  · have : 5 * (I.t + 1) ≤ min v.length (5 * (I.t + 1)) := by omega
    simp only [this, hL, if_true, top_bit_eq cf hcf I v (I.t + 1) le_rfl]
  · have : ¬ 5 * (I.t + 1) ≤ min v.length (5 * (I.t + 1)) := by omega
    simp only [this, hL, if_false]

include hcf hsd in
theorem top_comp_eq (x : LocalInit × View) :
    top_comp cf sd (toD x) = encLocalOutput ((Gen.PiBA FracMatch.fracMM).wireStep x) := by
  obtain ⟨I, v⟩ := x
  simp only [top_comp, Protocol.wireStep, encLocalOutput, encList, top_sends_eq cf hcf sd hsd,
    top_dec_eq cf hcf, List.flatMap_map, List.append_assoc]
  congr 1
  · apply List.flatMap_congr
    intro a _
    cases a <;> rfl
  · congr 1
    cases (Gen.PiBA FracMatch.fracMM).decide I v <;> rfl

end Corr

section PT
open Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable (cf : LT × ℕ × ℕ × ℕ × Bool × Row × Row → Option Bool)
  (hcfp : ComputableTidilyInPolyTime cf encCFIn (Turing.MultiTapeTM.encOption encBool))

variable {α : Type} {encA : α ↪ List Bool}

theorem top_row_pt {d : α → LT × Rows} {r : α → ℕ}
    (hd : ComputableTidilyInPolyTime d encA encD)
    (hr : ComputableTidilyInPolyTime r encA Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => top_row (d a) (r a)) encA encRow := by
  unfold top_row
  exact (listGetD (encA := encRow) (encL := encRows) []).comp ((snd encLT encRows).comp hd |>.prod hr)

theorem top_c5_pt {j : α → ℕ} (hj : ComputableTidilyInPolyTime j encA Turing.MultiTapeTM.encUnary) (c : ℕ) :
    ComputableTidilyInPolyTime (fun a => 5 * j a + c) encA Turing.MultiTapeTM.encUnary := by
  fun_prop

theorem top_d1_pt {d : α → LT × Rows} (hd : ComputableTidilyInPolyTime d encA encD) :
    ComputableTidilyInPolyTime (fun a => (d a).1) encA encLT := (fst encLT encRows).comp hd

include hcfp in
theorem top_cf_pt {d : α → LT × Rows} {j call : α → ℕ} {x : α → Bool} {r0 r1 : α → ℕ}
    (hd : ComputableTidilyInPolyTime d encA encD)
    (hj : ComputableTidilyInPolyTime j encA Turing.MultiTapeTM.encUnary)
    (hc : ComputableTidilyInPolyTime call encA Turing.MultiTapeTM.encUnary)
    (hx : ComputableTidilyInPolyTime x encA encBool)
    (h0 : ComputableTidilyInPolyTime r0 encA Turing.MultiTapeTM.encUnary)
    (h1 : ComputableTidilyInPolyTime r1 encA Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime
      (fun a => cf ((d a).1, 2, j a, call a, x a, top_row (d a) (r0 a), top_row (d a) (r1 a)))
      encA (Turing.MultiTapeTM.encOption encBool) := by
  have hr0 := top_row_pt hd h0
  have hr1 := top_row_pt hd h1
  have hd1 := top_d1_pt hd
  exact hcfp.comp (by fun_prop)

include hcfp in
theorem top_gf_pt {d : α → LT × Rows} {j : α → ℕ} {x : α → Bool}
    (hd : ComputableTidilyInPolyTime d encA encD)
    (hj : ComputableTidilyInPolyTime j encA Turing.MultiTapeTM.encUnary)
    (hx : ComputableTidilyInPolyTime x encA encBool) :
    ComputableTidilyInPolyTime (fun a => top_gf cf (d a) (j a) (x a)) encA
      (Turing.MultiTapeTM.encPair encBool encBool) := by
  have hc := top_cf_pt cf hcfp hd hj (const 0) hx (top_c5_pt hj 0) (top_c5_pt hj 1)
  simp only [add_zero] at hc
  unfold top_gf
  exact ((optionGetD encBool).comp (hc.prod (const false))).prod
    (decide_eq' hc (const (some false)))

include hcfp in
theorem top_gr_pt {d : α → LT × Rows} {j : α → ℕ} {x : α → Bool}
    (hd : ComputableTidilyInPolyTime d encA encD)
    (hj : ComputableTidilyInPolyTime j encA Turing.MultiTapeTM.encUnary)
    (hx : ComputableTidilyInPolyTime x encA encBool) :
    ComputableTidilyInPolyTime (fun a => top_gr cf (d a) (j a) (x a)) encA
      (Turing.MultiTapeTM.encPair encBool encBool) := by
  have hgf := top_gf_pt cf hcfp hd hj hx
  have hgf1 := (fst encBool encBool).comp hgf
  have hgf2 := (snd encBool encBool).comp hgf
  have ho := top_cf_pt cf hcfp hd hj (const 1) hgf1 (top_c5_pt hj 2) (top_c5_pt hj 3)
  unfold top_gr
  exact ((optionGetD encBool).comp (ho.prod (const true))).prod
    (bool_or.comp (hgf2.prod (decide_eq' ho (const (some true)))))

theorem top_king_pt {c : α → Option (List Bool)}
    (hc : ComputableTidilyInPolyTime c encA (Turing.MultiTapeTM.encOption encBits)) :
    ComputableTidilyInPolyTime (fun a => top_king (c a)) encA encBool := by
  unfold top_king
  exact decide_eq' hc (const _)

theorem top_self_pt {d : α → LT × Rows} (hd : ComputableTidilyInPolyTime d encA encD) :
    ComputableTidilyInPolyTime (fun a => (d a).1.2.2.2.2.1) encA Turing.MultiTapeTM.encNat := by
  have hd1 := top_d1_pt hd
  fun_prop

theorem top_t_pt {d : α → LT × Rows} (hd : ComputableTidilyInPolyTime d encA encD) :
    ComputableTidilyInPolyTime (fun a => (d a).1.2.1) encA Turing.MultiTapeTM.encUnary := by
  have hd1 := top_d1_pt hd
  fun_prop

theorem top_n_pt {d : α → LT × Rows} (hd : ComputableTidilyInPolyTime d encA encD) :
    ComputableTidilyInPolyTime (fun a => (d a).1.1) encA Turing.MultiTapeTM.encUnary := by
  have hd1 := top_d1_pt hd
  fun_prop

theorem top_input_pt {d : α → LT × Rows} (hd : ComputableTidilyInPolyTime d encA encD) :
    ComputableTidilyInPolyTime (fun a => (d a).1.2.2.2.2.2.2.2.1) encA
      (Turing.MultiTapeTM.encOption encBool) := by
  have hd1 := top_d1_pt hd
  fun_prop

theorem top_eqj_pt {d : α → LT × Rows} {j : α → ℕ} (hd : ComputableTidilyInPolyTime d encA encD)
    (hj : ComputableTidilyInPolyTime j encA Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => decide ((d a).1.2.2.2.2.1 = j a)) encA encBool :=
  decide_eq' (top_self_pt hd) (unary_to_binary.comp hj)

include hcfp in
theorem top_step_pt {d : α → LT × Rows} {j : α → ℕ} {x : α → Bool}
    (hd : ComputableTidilyInPolyTime d encA encD)
    (hj : ComputableTidilyInPolyTime j encA Turing.MultiTapeTM.encUnary)
    (hx : ComputableTidilyInPolyTime x encA encBool) :
    ComputableTidilyInPolyTime (fun a => top_step cf (d a) (x a) (j a)) encA encBool := by
  have hgr := top_gr_pt cf hcfp hd hj hx
  have hgr1 := (fst encBool encBool).comp hgr
  have hgr2 := (snd encBool encBool).comp hgr
  have hrow := top_row_pt hd (top_c5_pt hj 4)
  have hk := top_king_pt ((listGetD (encA := Turing.MultiTapeTM.encOption encBits) (encL := encRow)
    none).comp (hrow.prod hj))
  unfold top_step
  exact cond hgr2 hgr1 (ite_decide (top_eqj_pt hd hj) hgr1 hk)

include hcfp in
theorem top_bit_pt {d : α → LT × Rows} {j : α → ℕ}
    (hd : ComputableTidilyInPolyTime d encA encD)
    (hj : ComputableTidilyInPolyTime j encA Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => top_bit cf (d a) (j a)) encA encBool := by
  unfold top_bit
  have hstep : ComputableTidilyInPolyTime
      (fun p : (α × Bool) × ℕ => top_step cf (d p.1.1) p.1.2 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encA encBool) Turing.MultiTapeTM.encUnary)
      encBool :=
    top_step_pt cf hcfp (hd.comp ((fst encA encBool).comp (fst _ _))) (snd _ _)
      ((snd encA encBool).comp (fst _ _))
  have hinit : ComputableTidilyInPolyTime (fun a => ((d a).1.2.2.2.2.2.2.2.1).getD false) encA encBool :=
    (optionGetD encBool).comp ((top_input_pt hd).prod (const false))
  exact foldlWithInput_of_bounded_growth (encA := Turing.MultiTapeTM.encUnary)
    (encL := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
    (step := fun a x j' => top_step cf (d a) x j') hinit
    ⟨range.comp hj, hstep, inferInstance, inferInstance⟩
    (growth := fun _ => 1) ⟨Turing.MultiTapeTM.PolyBounded.const 1, fun _ _ _ _ => by simp⟩

variable (sd : LT × ℕ × ℕ × ℕ × Bool × Row × ℕ → List (Option (List Bool)))
  (hsdp : ComputableTidilyInPolyTime sd encSDIn encSends)

theorem top_len_pt {d : α → LT × Rows} (hd : ComputableTidilyInPolyTime d encA encD) :
    ComputableTidilyInPolyTime (fun a => (d a).2.length) encA Turing.MultiTapeTM.encUnary :=
  (length_list encRow).comp ((snd encLT encRows).comp hd)

include hcfp hsdp in
theorem top_sends_pt {d : α → LT × Rows} (hd : ComputableTidilyInPolyTime d encA encD) :
    ComputableTidilyInPolyTime (fun a => top_sends cf sd (d a)) encA encSends := by
  have hL := top_len_pt hd
  have hj : ComputableTidilyInPolyTime (fun a => (d a).2.length / 5) encA
      Turing.MultiTapeTM.encUnary := (unary_div_const 5).comp hL
  have hs : ComputableTidilyInPolyTime (fun a => (d a).2.length % 5) encA
      Turing.MultiTapeTM.encUnary := unary_mod.comp (hL.prod (const 5))
  have hs2 : ComputableTidilyInPolyTime (fun a => (d a).2.length % 5 - 2) encA
      Turing.MultiTapeTM.encUnary := unary_sub.comp (hs.prod (const 2))
  have ht := top_t_pt hd
  have hT : ComputableTidilyInPolyTime (fun a => 5 * ((d a).1.2.1 + 1)) encA
      Turing.MultiTapeTM.encUnary := by fun_prop
  have hd1 := top_d1_pt hd
  have hbit := top_bit_pt cf hcfp hd hj
  have hgf1 := (fst encBool encBool).comp (top_gf_pt cf hcfp hd hj hbit)
  have hgr1 := (fst encBool encBool).comp (top_gr_pt cf hcfp hd hj hbit)
  have hr0 := top_row_pt hd (top_c5_pt hj 0)
  have hr2 := top_row_pt hd (top_c5_pt hj 2)
  simp only [add_zero] at hr0
  have hA : ComputableTidilyInPolyTime (fun a => sd ((d a).1, 2, (d a).2.length / 5, 0,
      top_bit cf (d a) ((d a).2.length / 5), top_row (d a) (5 * ((d a).2.length / 5)),
      (d a).2.length % 5)) encA encSends :=
    hsdp.comp (hd1.prod ((const 2).prod (hj.prod ((const 0).prod (hbit.prod (hr0.prod hs))))))
  have hB : ComputableTidilyInPolyTime (fun a => sd ((d a).1, 2, (d a).2.length / 5, 1,
      (top_gf cf (d a) ((d a).2.length / 5) (top_bit cf (d a) ((d a).2.length / 5))).1,
      top_row (d a) (5 * ((d a).2.length / 5) + 2), (d a).2.length % 5 - 2)) encA encSends :=
    hsdp.comp (hd1.prod ((const 2).prod (hj.prod ((const 1).prod (hgf1.prod (hr2.prod hs2))))))
  have hkm : ComputableTidilyInPolyTime top_kmsg encBool encBits := of_finite top_kmsg
  have hC : ComputableTidilyInPolyTime (fun a => List.replicate (d a).1.1
      (some (top_kmsg (top_gr cf (d a) ((d a).2.length / 5)
        (top_bit cf (d a) ((d a).2.length / 5))).1))) encA encSends :=
    replicate (top_n_pt hd) ((optionSome encBits).comp (hkm.comp hgr1))
  unfold top_sends
  exact ite_decide (unary_lt' hL hT)
    (ite_decide (unary_lt' hs (const 2)) hA
      (ite_decide (unary_lt' hs (const 4)) hB
        (ite_decide (top_eqj_pt hd hj) hC (const []))))
    (const [])

include hcfp in
theorem top_dec_pt {d : α → LT × Rows} (hd : ComputableTidilyInPolyTime d encA encD) :
    ComputableTidilyInPolyTime (fun a => top_dec cf (d a)) encA
      (Turing.MultiTapeTM.encOption encBool) := by
  have ht := top_t_pt hd
  have hT : ComputableTidilyInPolyTime (fun a => 5 * ((d a).1.2.1 + 1)) encA
      Turing.MultiTapeTM.encUnary := by fun_prop
  have ht1 : ComputableTidilyInPolyTime (fun a => (d a).1.2.1 + 1) encA
      Turing.MultiTapeTM.encUnary := by fun_prop
  unfold top_dec
  exact ite_decide (unary_le' hT (top_len_pt hd))
    ((optionSome encBool).comp (top_bit_pt cf hcfp hd ht1)) (const none)

theorem top_optBits_pt :
    ComputableTidilyInPolyTime top_optBits (Turing.MultiTapeTM.encOption encBits) encBits := by
  have h : top_optBits = fun c : Option (List Bool) => c.elim [false] (fun w => true :: w) := by
    funext c; cases c <;> rfl
  rw [h]
  exact optionElimWithInput (Turing.MultiTapeTM.ComputableTidilyInPolyTime.id' (encIn := Turing.MultiTapeTM.encOption encBits))
    (const [false]) (bitsCons (const true) (snd _ _))

include hcfp hsdp in
theorem top_comp_pt : ComputableTidilyInPolyTime (top_comp cf sd) encD encBits := by
  have hd : ComputableTidilyInPolyTime (fun d : LT × Rows => d) encD encD := id'
  have hdb : ComputableTidilyInPolyTime top_decBits (Turing.MultiTapeTM.encOption encBool) encBits :=
    of_finite top_decBits
  have hF := flatMapToBitsWithInput (top_sends_pt cf hcfp sd hsdp hd)
    (f := fun _ c => true :: top_optBits c)
    (bitsCons (const true) (top_optBits_pt.comp (snd _ _)))
  unfold top_comp
  exact bitsAppend hF (bitsAppend (const [false]) (hdb.comp (top_dec_pt cf hcfp hd)))

end PT

theorem comp_exists
    (cf : LT × ℕ × ℕ × ℕ × Bool × Row × Row → Option Bool) (hcf : ConfirmSpec cf)
    (hcfp : ComputableTidilyInPolyTime cf encCFIn (Turing.MultiTapeTM.encOption encBool))
    (sd : LT × ℕ × ℕ × ℕ × Bool × Row × ℕ → List (Option (List Bool))) (hsd : SendSpec sd)
    (hsdp : ComputableTidilyInPolyTime sd encSDIn encSends) :
    ∃ comp : LT × Rows → List Bool, ComputableTidilyInPolyTime comp encD encBits ∧
      ∀ x : LocalInit × View,
        comp (toD x) = encLocalOutput ((Gen.PiBA FracMatch.fracMM).wireStep x) := by
  exact ⟨top_comp cf sd, top_comp_pt cf hcfp sd hsdp, top_comp_eq cf hcf sd hsd⟩

end ShiAuthentication.BA.Poly



namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA
open Turing

def reindex {α α' β : Type} {αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (ea' : α' → List αΓ) (g : α' → α)
    (hg : ∀ a, ea (g a) = ea' a) : TM2ComputableInPolyTime ea' eb (f ∘ g) where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by
    have := h.outputsFun (g a)
    rw [hg a] at this
    exact this

def recast {α β β' : Type} {αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (eb' : β' → List βΓ) (f' : α → β')
    (hf : ∀ a, eb (f a) = eb' (f' a)) : TM2ComputableInPolyTime ea eb' f' where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by
    have := h.outputsFun a
    rw [hf a] at this
    exact this

theorem polytime_fracMM : PolyTimeLocal (Gen.PiBA FracMatch.fracMM) := by
  obtain ⟨sc, hsc, hscp⟩ := scan_exists
  obtain ⟨pd, hpd, hpdp⟩ := pd_exists
  obtain ⟨pf, hpf, hpfp⟩ := pf_exists sc hsc hscp pd hpd hpdp
  obtain ⟨mmL, hmm, hmmp⟩ := mmL_exists
  obtain ⟨cf, hcf, hcfp⟩ := cf_exists pd hpd hpdp pf hpf hpfp mmL hmm hmmp
  obtain ⟨sd, hsd, hsdp⟩ := sd_exists pd hpd hpdp
  obtain ⟨dec, hdecp, hdec⟩ := dec_exists sc hsc hscp
  obtain ⟨comp, hcompp, hcomp⟩ := comp_exists cf hcf hcfp sd hsd hsdp
  have hf := hcompp.comp hdecp
  obtain ⟨h⟩ := MultiTapeTM.computableInPolyTime_to_tm2 hf.computableInPolyTime
  refine ⟨recast (reindex h encLocalInput encLocalInput (fun _ => rfl)) encLocalOutput
    (Gen.PiBA FracMatch.fracMM).wireStep (fun x => ?_)⟩
  simp only [Function.comp_apply, MultiTapeTM.encBits_apply, hdec, hcomp]

end ShiAuthentication.BA.Poly

open ShiAuthentication.BA in
theorem ShiAuth_polytime_matchBound_exists :
    ∃ mm : Finset (ℕ × ℕ) → ℕ, Gen.MatchBound mm ∧ PolyTimeLocal (Gen.PiBA mm) :=
  ⟨FracMatch.fracMM, Poly.fracMM_matchBound, Poly.polytime_fracMM⟩

theorem solution :
    ∃ mm : Finset (ℕ × ℕ) → ℕ, ShiAuthentication.BA.Gen.MatchBound mm ∧
      ShiAuthentication.BA.PolyTimeLocal (ShiAuthentication.BA.Gen.PiBA mm) :=
  ShiAuth_polytime_matchBound_exists
