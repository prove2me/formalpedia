-- Prove2me | solution 1 for OptORAM.optorama_reb_generic
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:26:06.465504+00:00
-- url     : https://prove2.me/submissions/57c30cf6-473b-49b8-bb78-5a8df2c3b26e

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Definitions.hex_7c.hex_f2.Def_OptORAMReb
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
variable {σ : Type}
def lexec : List (LIns σ w) → σ → Mem w → σ × Mem w × List (LReq w)
  | [], s, m => (s, m, [])
  | .rd a u :: p, s, m =>
    let x := lexec p (u s (m (a s))) m
    (x.1, x.2.1, (false, a s, Word.zero w) :: x.2.2)
  | .wr a v u :: p, s, m =>
    let x := lexec p (u s) (Function.update m (a s) (v s))
    (x.1, x.2.1, (true, a s, v s) :: x.2.2)
  | .up u :: p, s, m => lexec p (u s) m
theorem lexec_append (p q : List (LIns σ w)) (s : σ) (m : Mem w) :
    lexec (p ++ q) s m =
      ((lexec q (lexec p s m).1 (lexec p s m).2.1).1,
        (lexec q (lexec p s m).1 (lexec p s m).2.1).2.1,
        (lexec p s m).2.2 ++ (lexec q (lexec p s m).1 (lexec p s m).2.1).2.2) := by
  induction p generalizing s m with
  | nil => rfl
  | cons i p ih => cases i <;> simp only [List.cons_append, lexec, ih]
theorem lexec_fst_append (p q : List (LIns σ w)) (s : σ) (m : Mem w) :
    (lexec (p ++ q) s m).1 = (lexec q (lexec p s m).1 (lexec p s m).2.1).1 := by
  rw [lexec_append]
theorem lexec_mem_append (p q : List (LIns σ w)) (s : σ) (m : Mem w) :
    (lexec (p ++ q) s m).2.1 = (lexec q (lexec p s m).1 (lexec p s m).2.1).2.1 := by
  rw [lexec_append]
theorem arr_length (m : Mem w) (base len : ℕ) : (arr m base len).length = len := by
  simp [arr]
theorem arr_getElem (m : Mem w) (base len j : ℕ) (hj : j < (arr m base len).length) :
    (arr m base len)[j] = entAt m base j := by
  simp [arr]
theorem key_entAt (m : Mem w) (base j : ℕ) : key (entAt m base j) = (m (base + 3 * j)).val := by
  simp [key, entAt]
def lbc (k : ℕ) (xs : List (Ent w)) : ℕ := (xs.takeWhile fun e => decide (key e < k)).length
theorem lbc_le (k : ℕ) (xs : List (Ent w)) : lbc k xs ≤ xs.length :=
  List.IsPrefix.length_le (List.takeWhile_prefix _)
theorem lt_iff_lbc (k : ℕ) : ∀ (xs : List (Ent w)), Sorted xs →
    ∀ j (hj : j < xs.length), (key xs[j] < k ↔ j < lbc k xs) := by
  intro xs
  induction xs with
  | nil => intro _ j hj; simp at hj
  | cons x t ih =>
    intro hs j hj
    have hs' : Sorted t := (List.pairwise_cons.mp hs).2
    have hx : ∀ y ∈ t, key x ≤ key y := (List.pairwise_cons.mp hs).1
    by_cases hk : key x < k
    · have : lbc k (x :: t) = lbc k t + 1 := by
        simp [lbc, hk]
      rw [this]
      rcases j with _ | j
      · simp [hk]
      · simp only [List.getElem_cons_succ]
        rw [ih hs' j (by simpa using hj)]; omega
    · have : lbc k (x :: t) = 0 := by
        simp [lbc, hk]
      rw [this]
      rcases j with _ | j
      · simp [hk]
      · have hj2 : j < t.length := by simpa using hj
        simp only [List.getElem_cons_succ]
        have := hx (t[j]'hj2) (List.getElem_mem _)
        constructor
        · intro h; omega
        · intro h; omega
theorem find_sorted (k : ℕ) : ∀ (xs : List (Ent w)), Sorted xs →
    xs.find? (fun e => decide (key e = k)) =
      (xs[lbc k xs]?).filter (fun e => decide (key e = k)) := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x t ih =>
    intro hs
    have hs' : Sorted t := (List.pairwise_cons.mp hs).2
    have hx : ∀ y ∈ t, key x ≤ key y := (List.pairwise_cons.mp hs).1
    by_cases hk : key x < k
    · have e1 : lbc k (x :: t) = lbc k t + 1 := by
        simp [lbc, hk]
      have hne : key x ≠ k := by omega
      rw [e1]
      simp only [List.find?_cons, hne, decide_false]
      rw [ih hs']
      simp
    · have e1 : lbc k (x :: t) = 0 := by
        simp [lbc, hk]
      rw [e1]
      by_cases he : key x = k
      · simp [Option.filter, he]
      · simp only [List.find?_cons, he, decide_false, List.getElem?_cons_zero]
        rw [show Option.filter (fun e => decide (key e = k)) (some x) = none by simp [Option.filter, he]]
        rw [List.find?_eq_none]
        intro y hy
        have := hx y hy
        simp; omega
theorem probes_spec (base len : ℕ) (m : Mem w) (k c : ℕ)
    (hc : ∀ j < len, ((m (base + 3 * j)).val < k ↔ j < c)) (hcl : c ≤ len) :
    ∀ (b : ℕ) (s : DS w), s.key = k → s.pos ≤ c → c + 1 ≤ s.pos + 2 ^ b →
      (lexec (probes base len b) s m).2.1 = m ∧
        (lexec (probes base len b) s m).1 = { s with pos := c } := by
  intro b
  induction b with
  | zero =>
    intro s _ h1 h2
    have : s.pos = c := by simp at h2; omega
    refine ⟨rfl, ?_⟩
    simp only [probes, lexec]
    cases s; simp_all
  | succ b ih =>
    intro s hk h1 h2
    have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; omega
    simp only [probes, probe, lexec]
    by_cases hj : s.pos + 2 ^ b - 1 < len
    · have hmin : min (s.pos + 2 ^ b - 1) (len - 1) = s.pos + 2 ^ b - 1 := by omega
      rw [hmin]
      by_cases hv : (m (base + 3 * (s.pos + 2 ^ b - 1))).val < s.key
      · rw [if_pos ⟨hj, hv⟩]
        have hlt : s.pos + 2 ^ b - 1 < c := (hc _ hj).1 (hk ▸ hv)
        obtain ⟨e1, e2⟩ := ih { s with pos := s.pos + 2 ^ b } hk (by simp; omega)
          (by simp; omega)
        exact ⟨e1, by rw [e2]⟩
      · rw [if_neg (fun h => hv h.2)]
        have hge : ¬ s.pos + 2 ^ b - 1 < c := fun h => hv (hk ▸ (hc _ hj).2 h)
        exact ih s hk h1 (by omega)
    · rw [if_neg (fun h => hj h.1)]
      exact ih s hk h1 (by omega)
theorem update3 (e : Ent w) (f : Fin 3 → Word w) :
    Function.update (Function.update (Function.update e 0 (f 0)) 1 (f 1)) 2 (f 2) = f := by
  funext i
  fin_cases i <;> simp [Function.update]
theorem srch_spec (base len nb : ℕ) (m : Mem w) (hs : Sorted (arr m base len))
    (hnb : len < 2 ^ nb) (s : DS w) :
    (lexec (srch base len nb) s m).2.1 = m ∧
      (lexec (srch base len nb) s m).1.key = s.key ∧
      (lexec (srch base len nb) s m).1.res =
        s.res.or ((arr m base len).find? fun e => decide (key e = s.key)) := by
  set xs := arr m base len with hxs
  set c := lbc s.key xs
  have hcl : c ≤ len := by have := lbc_le s.key xs; rwa [arr_length] at this
  have hc : ∀ j < len, ((m (base + 3 * j)).val < s.key ↔ j < c) := by
    intro j hj
    have hj' : j < xs.length := by rw [arr_length]; exact hj
    have := lt_iff_lbc s.key xs hs j hj'
    have e : xs[j] = entAt m base j := arr_getElem m base len j hj'
    rwa [e, key_entAt] at this
  obtain ⟨e1, e2⟩ := probes_spec base len m s.key c hc hcl nb { s with pos := 0 } rfl
    (Nat.zero_le _) (by simp; omega)
  simp only [srch, lexec]
  rw [lexec_append, e1, e2]
  simp only [fetch, lexec]
  set i := min c (len - 1)
  have hent : Function.update (Function.update (Function.update s.hx 0 (m (base + 3 * i + 0))) 1
      (m (base + 3 * i + 1))) 2 (m (base + 3 * i + 2)) = entAt m base i :=
    update3 s.hx (entAt m base i)
  refine ⟨by first | rfl | trivial, ?_, ?_⟩
  · simp only [accum, hent]; split_ifs <;> rfl
  · rw [find_sorted s.key xs hs]
    simp only [accum, hent]
    by_cases hlt : c < len
    · have hi : i = c := by omega
      have hcx : c < xs.length := by rw [arr_length]; exact hlt
      have e : xs[c] = entAt m base i := by rw [hi]; exact arr_getElem m base len c hcx
      rw [List.getElem?_eq_getElem hcx, e]
      rcases hr : s.res with _ | r
      · by_cases hk : key (entAt m base i) = s.key
        · rw [hi] at hk; simp [Option.filter, hk, hlt, hi]
        · rw [hi] at hk; simp [Option.filter, hk, hi]
      · simp
    · have hcx : ¬ c < xs.length := by rw [arr_length]; exact hlt
      rw [List.getElem?_eq_none (by omega)]
      simp [hlt]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
def mle (x y : Ent w) : Bool := decide (key x ≤ key y)
theorem sorted_merge {xs ys : List (Ent w)} (hx : Sorted xs) (hy : Sorted ys) :
    Sorted (xs.merge ys mle) := by
  have : Std.Total (fun a b : Ent w => key a ≤ key b) := ⟨fun a b => le_total _ _⟩
  have : IsTrans (Ent w) (fun a b => key a ≤ key b) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  exact List.Pairwise.merge hx hy
theorem find_none_of_gt {k : ℕ} {x : Ent w} {t : List (Ent w)} (hs : Sorted (x :: t))
    (hk : k < key x) : (x :: t).find? (fun e => decide (key e = k)) = none := by
  rw [List.find?_eq_none]
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · simp; omega
  · have := (List.pairwise_cons.mp hs).1 y hy
    simp; omega
theorem find_merge (k : ℕ) : ∀ (n : ℕ) (xs ys : List (Ent w)), xs.length + ys.length = n →
    Sorted xs → Sorted ys →
    (xs.merge ys mle).find? (fun e => decide (key e = k)) =
      (xs.find? fun e => decide (key e = k)).or (ys.find? fun e => decide (key e = k)) := by
  intro n
  induction n with
  | zero =>
    intro xs ys hn _ _
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx hy; simp
  | succ n ih =>
    intro xs ys hn hsx hsy
    rcases xs with _ | ⟨x, t⟩
    · simp
    rcases ys with _ | ⟨y, r⟩
    · simp
    rw [List.cons_merge_cons]
    have hst : Sorted t := (List.pairwise_cons.mp hsx).2
    have hsr : Sorted r := (List.pairwise_cons.mp hsy).2
    by_cases hle : key x ≤ key y
    · rw [if_pos (by simp [mle, hle])]
      by_cases hkx : key x = k
      · simp [List.find?_cons, hkx]
      · simp only [List.find?_cons, hkx, decide_false]
        exact ih t (y :: r) (by simp at hn ⊢; omega) hst hsy
    · rw [if_neg (by simp [mle, hle])]
      by_cases hky : key y = k
      · rw [find_none_of_gt hsx (by omega)]
        simp [List.find?_cons, hky]
      · simp only [List.find?_cons, hky, decide_false]
        rw [ih (x :: t) r (by simp at hn ⊢; omega) hsx hsr]
        simp only [List.find?_cons]
def put3 (m : Mem w) (d o : ℕ) (e : Ent w) : Mem w :=
  Function.update (Function.update (Function.update m (d + 3 * o + 0) (e 0)) (d + 3 * o + 1) (e 1))
    (d + 3 * o + 2) (e 2)
theorem put3_apply (m : Mem w) (d o : ℕ) (e : Ent w) (x : ℕ) :
    put3 m d o e x = if x = d + 3 * o + 0 then e 0 else if x = d + 3 * o + 1 then e 1
      else if x = d + 3 * o + 2 then e 2 else m x := by
  unfold put3
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega
theorem entAt_put3_self (m : Mem w) (d o : ℕ) (e : Ent w) : entAt (put3 m d o e) d o = e := by
  funext c
  simp only [entAt, put3_apply]
  fin_cases c <;> simp
theorem entAt_put3_ne (m : Mem w) (d o o' : ℕ) (e : Ent w) (h : o' ≠ o) :
    entAt (put3 m d o e) d o' = entAt m d o' := by
  funext c
  simp only [entAt, put3_apply]
  have := c.isLt
  split_ifs <;> first | rfl | omega
theorem put3_out (m : Mem w) (d o : ℕ) (e : Ent w) (x : ℕ) (h : x < d + 3 * o ∨ d + 3 * o + 3 ≤ x) :
    put3 m d o e x = m x := by
  rw [put3_apply]; split_ifs <;> first | rfl | omega
def advXs (s : DS w) (e : Ent w) : DS w := { s with pos := s.pos + 1, fl := true, hx := e }
def advYs (s : DS w) (e : Ent w) : DS w := { s with j := s.j + 1, fl := false, hy := e }
theorem mStep_exec (a la b lb d : ℕ) (s : DS w) (m : Mem w) :
    (lexec (mStep a la b lb d) s m).2.1 = put3 m d (s.pos + s.j) (outE la lb s) ∧
    (lexec (mStep a la b lb d) s m).1 =
      if takeX la lb s then
        advXs s (entAt (put3 m d (s.pos + s.j) (outE la lb s)) a (min (s.pos + 1) (la - 1)))
      else
        advYs s (entAt (put3 m d (s.pos + s.j) (outE la lb s)) b (min (s.j + 1) (lb - 1))) := by
  refine ⟨rfl, ?_⟩
  cases h : takeX la lb s
  · simp only [mStep, lexec, emitW, rdH, advS, h, Bool.false_eq_true, if_false, id, advYs]
    congr 1
    exact update3 s.hy (entAt (put3 m d (s.pos + s.j) (outE la lb s)) b (min (s.j + 1) (lb - 1)))
  · simp only [mStep, lexec, emitW, rdH, advS, h, if_true, id, advXs]
    congr 1
    exact update3 s.hx (entAt (put3 m d (s.pos + s.j) (outE la lb s)) a (min (s.pos + 1) (la - 1)))
structure MInv (m0 : Mem w) (a la b lb d : ℕ) (s : DS w) (m : Mem w) : Prop where
  hi : s.pos ≤ la
  hj : s.j ≤ lb
  hx : s.pos < la → s.hx = entAt m0 a s.pos
  hy : s.j < lb → s.hy = entAt m0 b s.j
  hdrop : (List.merge (arr m0 a la) (arr m0 b lb) mle).drop (s.pos + s.j) =
    List.merge ((arr m0 a la).drop s.pos) ((arr m0 b lb).drop s.j) mle
  hout : ∀ o < s.pos + s.j,
    some (entAt m d o) = (List.merge (arr m0 a la) (arr m0 b lb) mle)[o]?
  hframe : ∀ x, x < d ∨ d + 3 * (la + lb) ≤ x → m x = m0 x
theorem drop_arr (m : Mem w) (a la i : ℕ) (hi : i < la) :
    (arr m a la).drop i = entAt m a i :: (arr m a la).drop (i + 1) := by
  have hl : i < (arr m a la).length := by rw [arr_length]; exact hi
  rw [List.drop_eq_getElem_cons hl, arr_getElem]
theorem drop_arr_end (m : Mem w) (a la : ℕ) : (arr m a la).drop la = [] := by
  apply List.drop_eq_nil_of_le; rw [arr_length]
theorem head_tail_of_drop {M t : List (Ent w)} {o : ℕ} {e : Ent w} (h : M.drop o = e :: t) :
    M[o]? = some e ∧ M.drop (o + 1) = t := by
  constructor
  · have := congrArg (fun l => l[0]?) h
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
    exact this
  · rw [← List.drop_drop, h]; rfl
theorem entAt_frame {m m0 : Mem w} {a la d n i : ℕ} (hf : ∀ x, x < d ∨ d + n ≤ x → m x = m0 x)
    (hdis : a + 3 * la ≤ d ∨ d + n ≤ a) (hi : i < la) : entAt m a i = entAt m0 a i := by
  funext c
  simp only [entAt]
  apply hf
  have := c.isLt
  omega
theorem mStep_inv (m0 : Mem w) (a la b lb d : ℕ)
    (hXd : a + 3 * la ≤ d ∨ d + 3 * (la + lb) ≤ a) (hYd : b + 3 * lb ≤ d ∨ d + 3 * (la + lb) ≤ b)
    (s : DS w) (m : Mem w) (hI : MInv m0 a la b lb d s m) (ho : s.pos + s.j < la + lb) :
    MInv m0 a la b lb d (lexec (mStep a la b lb d) s m).1 (lexec (mStep a la b lb d) s m).2.1 ∧
      (lexec (mStep a la b lb d) s m).1.pos + (lexec (mStep a la b lb d) s m).1.j =
        s.pos + s.j + 1 := by
  obtain ⟨e1, e2⟩ := mStep_exec a la b lb d s m
  rw [e1, e2]
  set o := s.pos + s.j with hoe
  set m1 := put3 m d o (outE la lb s) with hm1
  have hf1 : ∀ x, x < d ∨ d + 3 * (la + lb) ≤ x → m1 x = m0 x := by
    intro x hx
    rw [hm1, put3_out]
    · exact hI.hframe x hx
    · omega
  have hhead : (List.merge (arr m0 a la) (arr m0 b lb) mle).drop o =
      outE la lb s :: (if takeX la lb s then
        List.merge ((arr m0 a la).drop (s.pos + 1)) ((arr m0 b lb).drop s.j) mle
      else List.merge ((arr m0 a la).drop s.pos) ((arr m0 b lb).drop (s.j + 1)) mle) := by
    rw [hI.hdrop]
    by_cases hxl : s.pos < la
    · by_cases hyl : s.j < lb
      · rw [drop_arr m0 a la s.pos hxl, drop_arr m0 b lb s.j hyl, List.cons_merge_cons]
        have hX := hI.hx hxl
        have hY := hI.hy hyl
        by_cases hle : key s.hx ≤ key s.hy
        · have ht : takeX la lb s = true := by simp [takeX, hxl, hle]
          rw [if_pos (by simp [mle, ← hX, ← hY, hle])]
          simp only [outE, ht, if_true, hX]
        · have ht : takeX la lb s = false := by simp [takeX, hle]; omega
          rw [if_neg (by simp [mle, ← hX, ← hY, hle])]
          simp only [outE, ht, Bool.false_eq_true, if_false, hY]
      · have hyl' : s.j = lb := by have := hI.hj; omega
        have ht : takeX la lb s = true := by simp [takeX, hxl]; omega
        rw [hyl', drop_arr_end, List.merge_right, drop_arr m0 a la s.pos hxl]
        simp only [outE, ht, if_true, hI.hx hxl, drop_arr_end, List.merge_right]
    · have hxl' : s.pos = la := by have := hI.hi; omega
      have hyl : s.j < lb := by omega
      have ht : takeX la lb s = false := by simp [takeX, hxl]
      rw [hxl', drop_arr_end, List.nil_merge, drop_arr m0 b lb s.j hyl]
      simp only [outE, ht, Bool.false_eq_true, if_false, hI.hy hyl, drop_arr_end, List.nil_merge]
  obtain ⟨hget, hrest⟩ := head_tail_of_drop hhead
  have hout' : ∀ o' < o + 1, some (entAt m1 d o') =
      (List.merge (arr m0 a la) (arr m0 b lb) mle)[o']? := by
    intro o' ho'
    by_cases heq : o' = o
    · rw [heq, hm1, entAt_put3_self, hget]
    · rw [hm1, entAt_put3_ne _ _ _ _ _ heq]
      exact hI.hout o' (by omega)
  by_cases ht : takeX la lb s = true
  · rw [if_pos ht]
    rw [if_pos ht] at hrest
    have hxl : s.pos < la := by simp [takeX] at ht; exact ht.1
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [advXs, advYs]; omega
    · exact hI.hj
    · intro h
      simp only [advXs, advYs] at h ⊢
      rw [Nat.min_eq_left (by omega)]
      exact entAt_frame hf1 hXd h
    · exact hI.hy
    · simp only [advXs, advYs]; rw [show s.pos + 1 + s.j = o + 1 by omega, hrest]
    · simp only [advXs, advYs]; intro o' ho'; exact hout' o' (by omega)
    · exact hf1
    · simp only [advXs, advYs]; omega
  · rw [if_neg ht]
    rw [if_neg ht] at hrest
    have hyl : s.j < lb := by
      by_contra hc
      have hxl : s.pos < la := by omega
      apply ht; simp [takeX, hxl]; omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hI.hi
    · simp [advXs, advYs]; omega
    · exact hI.hx
    · intro h
      simp only [advXs, advYs] at h ⊢
      rw [Nat.min_eq_left (by omega)]
      exact entAt_frame hf1 hYd h
    · simp only [advXs, advYs]; rw [show s.pos + (s.j + 1) = o + 1 by omega, hrest]
    · simp only [advXs, advYs]; intro o' ho'; exact hout' o' (by omega)
    · exact hf1
    · simp only [advXs, advYs]; omega
theorem mSteps_inv (m0 : Mem w) (a la b lb d : ℕ)
    (hXd : a + 3 * la ≤ d ∨ d + 3 * (la + lb) ≤ a) (hYd : b + 3 * lb ≤ d ∨ d + 3 * (la + lb) ≤ b) :
    ∀ (t : ℕ) (s : DS w) (m : Mem w), MInv m0 a la b lb d s m → s.pos + s.j + t = la + lb →
      MInv m0 a la b lb d (lexec (mSteps a la b lb d t) s m).1
        (lexec (mSteps a la b lb d t) s m).2.1 ∧
      (lexec (mSteps a la b lb d t) s m).1.pos + (lexec (mSteps a la b lb d t) s m).1.j =
        la + lb := by
  intro t
  induction t with
  | zero => intro s m hI ht; exact ⟨hI, by simpa [mSteps, lexec] using ht⟩
  | succ t ih =>
    intro s m hI ht
    obtain ⟨hI', hpj⟩ := mStep_inv m0 a la b lb d hXd hYd s m hI (by omega)
    simp only [mSteps]
    rw [lexec_fst_append, lexec_mem_append]
    exact ih _ _ hI' (by omega)
theorem mInit_exec (a la b lb : ℕ) (s : DS w) (m : Mem w) :
    lexec (mInit a la b lb) s m = ({ s with pos := 0, j := 0, hx := entAt m a 0, hy := entAt m b 0 },
      m, (lexec (mInit a la b lb) s m).2.2) := by
  have hx := update3 s.hx (entAt m a (min 0 (la - 1)))
  have hy := update3 s.hy (entAt m b (min 0 (lb - 1)))
  rw [Nat.zero_min] at hx hy
  simp only [mInit, lexec, rdX, rdY, Nat.zero_min]
  simp only [entAt] at hx hy
  simp only [Prod.mk.injEq, and_true]
  congr 1
theorem mInit_inv (a la b lb d : ℕ) (s : DS w) (m : Mem w) :
    MInv m a la b lb d (lexec (mInit a la b lb) s m).1 (lexec (mInit a la b lb) s m).2.1 := by
  rw [mInit_exec]
  refine ⟨Nat.zero_le _, Nat.zero_le _, fun _ => rfl, fun _ => rfl, by simp, ?_, fun _ _ => rfl⟩
  intro o ho; simp at ho
theorem mergeP_spec (a la b lb d : ℕ) (s : DS w) (m : Mem w)
    (hXd : a + 3 * la ≤ d ∨ d + 3 * (la + lb) ≤ a) (hYd : b + 3 * lb ≤ d ∨ d + 3 * (la + lb) ≤ b) :
    arr (lexec (mergeP a la b lb d) s m).2.1 d (la + lb) =
        List.merge (arr m a la) (arr m b lb) mle ∧
      ∀ x, x < d ∨ d + 3 * (la + lb) ≤ x → (lexec (mergeP a la b lb d) s m).2.1 x = m x := by
  have h0 := mInit_inv (w := w) a la b lb d s m
  have hpj0 : (lexec (mInit a la b lb) s m).1.pos + (lexec (mInit a la b lb) s m).1.j = 0 := by
    rw [mInit_exec]; rfl
  obtain ⟨hI, _⟩ := mSteps_inv m a la b lb d hXd hYd (la + lb) _ _ h0 (by omega)
  simp only [mergeP]
  rw [lexec_mem_append]
  refine ⟨?_, hI.hframe⟩
  apply List.ext_getElem?
  intro o
  by_cases ho : o < la + lb
  · have hpj : (lexec (mSteps a la b lb d (la + lb)) (lexec (mInit a la b lb) s m).1
        (lexec (mInit a la b lb) s m).2.1).1.pos +
        (lexec (mSteps a la b lb d (la + lb)) (lexec (mInit a la b lb) s m).1
        (lexec (mInit a la b lb) s m).2.1).1.j = la + lb :=
      (mSteps_inv m a la b lb d hXd hYd (la + lb) _ _ h0 (by omega)).2
    rw [← hI.hout o (by omega)]
    simp [arr, ho]
  · rw [List.getElem?_eq_none (by rw [arr_length]; omega),
      List.getElem?_eq_none (by rw [List.length_merge, arr_length, arr_length]; omega)]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
theorem sA_eq (i : ℕ) : sA i = lA i + 3 * 2 ^ i := rfl
theorem lA_succ (i : ℕ) : lA (i + 1) = sA i + 3 * 2 ^ i := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simp only [lA, sA, pow_succ]; omega
theorem lA_mono {i j : ℕ} (h : i ≤ j) : lA i ≤ lA j := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  simp only [lA]; omega
theorem sA_mono {i j : ℕ} (h : i ≤ j) : sA i ≤ sA j := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simp only [sA]; omega
theorem lA_lt_sA (i : ℕ) : lA i < sA i := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [sA_eq]; omega
theorem sA_lt_lA_succ (i : ℕ) : sA i < lA (i + 1) := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [lA_succ]; omega
def AgreeL (m m' : Mem w) (n i : ℕ) : Prop :=
  ∀ j, i ≤ j → j < i + n → ∀ x, lA j ≤ x → x < sA j → m x = m' x
theorem arr_congr {m m' : Mem w} {base len : ℕ}
    (h : ∀ x, base ≤ x → x < base + 3 * len → m x = m' x) : arr m base len = arr m' base len := by
  simp only [arr]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  funext c
  simp only [entAt]
  apply h <;> have := c.isLt <;> omega
theorem AgreeL.tail {m m' : Mem w} {n i : ℕ} (h : AgreeL m m' (n + 1) i) : AgreeL m m' n (i + 1) :=
  fun j h1 h2 => h j (by omega) (by omega)
theorem AgreeL.level {m m' : Mem w} {n i : ℕ} (h : AgreeL m m' (n + 1) i) :
    arr m (lA i) (2 ^ i) = arr m' (lA i) (2 ^ i) :=
  arr_congr fun x h1 h2 => h i le_rfl (by omega) x h1 (by rw [sA_eq]; exact h2)
theorem viewL_congr {m m' : Mem w} : ∀ (n i c : ℕ), AgreeL m m' n i → viewL m n i c = viewL m' n i c
  | 0, _, _, _ => rfl
  | n + 1, i, c, h => by
    simp only [viewL, h.level, viewL_congr n (i + 1) (c / 2) h.tail]
theorem sortedL_congr {m m' : Mem w} : ∀ (n i c : ℕ), AgreeL m m' n i → SortedL m n i c →
    SortedL m' n i c
  | 0, _, _, _, _ => trivial
  | n + 1, i, c, h, hs => ⟨fun hc => h.level ▸ hs.1 hc, sortedL_congr n (i + 1) (c / 2) h.tail hs.2⟩
theorem agreeL_of_frame {m m' : Mem w} {n i lo hi : ℕ} (hf : ∀ x, x < lo ∨ hi ≤ x → m' x = m x)
    (hd : ∀ j, i ≤ j → j < i + n → sA j ≤ lo ∨ hi ≤ lA j) : AgreeL m m' n i := by
  intro j h1 h2 x hx1 hx2
  rcases hd j h1 h2 with h | h
  · exact (hf x (Or.inl (by omega))).symm
  · exact (hf x (Or.inr (by omega))).symm
theorem sorted_nil : Sorted ([] : List (Ent w)) := List.Pairwise.nil
theorem arr_zero (m : Mem w) (b : ℕ) : arr m b 0 = [] := rfl
theorem find_merge' (k : ℕ) {xs ys : List (Ent w)} (hx : Sorted xs) (hy : Sorted ys) :
    (xs.merge ys mle).find? (fk k) = (xs.find? (fk k)).or (ys.find? (fk k)) :=
  find_merge k _ xs ys rfl hx hy
theorem find_append (k : ℕ) (xs ys : List (Ent w)) :
    (xs ++ ys).find? (fk k) = (xs.find? (fk k)).or (ys.find? (fk k)) := List.find?_append
theorem insP_spec : ∀ (n i c : ℕ) (s : DS w) (m : Mem w), c + 1 < 2 ^ n →
    Sorted (arr m (sA i) (2 ^ i)) → SortedL m n i c →
    (∀ k, (viewL (lexec (insP n i c) s m).2.1 n i (c + 1)).find? (fk k) =
      (arr m (sA i) (2 ^ i) ++ viewL m n i c).find? (fk k)) ∧
    SortedL (lexec (insP n i c) s m).2.1 n i (c + 1) ∧
    (∀ x, x < lA i ∨ lA (i + n + 1) ≤ x → (lexec (insP n i c) s m).2.1 x = m x) := by
  intro n
  induction n with
  | zero => intro i c s m hc; simp at hc
  | succ n ih =>
    intro i c s m hc hX hL
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    by_cases hodd : c % 2 = 1
    ·
      simp only [insP, hodd, if_true]
      rw [lexec_mem_append]
      set m1 := (lexec (mergeP (sA i) (2 ^ i) (lA i) (2 ^ i) (sA (i + 1))) s m).2.1 with hm1
      set s1 := (lexec (mergeP (sA i) (2 ^ i) (lA i) (2 ^ i) (sA (i + 1))) s m).1
      have h2 : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; omega
      have hS : sA (i + 1) + 3 * 2 ^ (i + 1) = lA (i + 2) := (lA_succ (i + 1)).symm
      have hd1 : sA i + 3 * 2 ^ i ≤ sA (i + 1) := by
        rw [← lA_succ]; exact (lA_lt_sA (i + 1)).le
      have hd2 : lA i + 3 * 2 ^ i ≤ sA (i + 1) := by rw [← sA_eq]; exact sA_mono (by omega)
      obtain ⟨hm, hfr⟩ := mergeP_spec (sA i) (2 ^ i) (lA i) (2 ^ i) (sA (i + 1)) s m
        (Or.inl hd1) (Or.inl hd2)
      rw [h2, hS] at hfr
      rw [h2] at hm
      rw [← hm1] at hm hfr
      have hLi : Sorted (arr m (lA i) (2 ^ i)) := hL.1 hodd
      have hX' : Sorted (arr m1 (sA (i + 1)) (2 ^ (i + 1))) := by
        rw [hm]; exact sorted_merge hX hLi
      have hag : AgreeL m m1 n (i + 1) := by
        refine agreeL_of_frame (lo := sA (i + 1)) (hi := lA (i + 2)) hfr ?_
        intro j h1 _
        by_cases hj : j = i + 1
        · left; rw [hj]
        · right; exact lA_mono (by omega)
      have hL1 : SortedL m1 n (i + 1) (c / 2) := sortedL_congr n (i + 1) (c / 2) hag hL.2
      have hc' : c / 2 + 1 < 2 ^ n := by rw [pow_succ] at hc; omega
      obtain ⟨hf, hs, hfr2⟩ := ih (i + 1) (c / 2) s1 m1 hc' hX' hL1
      have hc2 : (c + 1) / 2 = c / 2 + 1 := by omega
      have hc3 : (c + 1) % 2 = 0 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro k
        have e1 : ∀ m' : Mem w, viewL m' (n + 1) i (c + 1) = viewL m' n (i + 1) (c / 2 + 1) := by
          intro m'; simp [viewL, hc3, hc2]
        have e2 : viewL m (n + 1) i c = arr m (lA i) (2 ^ i) ++ viewL m n (i + 1) (c / 2) := by
          simp [viewL, hodd]
        rw [e1, e2, hf k, find_append, hm, find_merge' k hX hLi,
          ← viewL_congr n (i + 1) (c / 2) hag, find_append, find_append, Option.or_assoc]
      · refine ⟨fun h => by omega, ?_⟩
        rw [hc2]; exact hs
      · intro x hx
        rw [hfr2 x (by
          rcases hx with hx | hx
          · left; exact lt_of_lt_of_le hx (lA_mono (by omega))
          · right; rw [show i + 1 + n + 1 = i + (n + 1) + 1 by omega]; exact hx)]
        apply hfr
        rcases hx with hx | hx
        · left; exact lt_of_lt_of_le hx (le_of_lt ((lA_lt_sA i).trans_le (sA_mono (by omega))))
        · right; exact le_trans (lA_mono (by omega)) hx
    ·
      have hev : c % 2 = 0 := by omega
      simp only [insP, hodd, if_false, copyP]
      obtain ⟨hm, hfr⟩ := mergeP_spec (sA i) (2 ^ i) (lA i) 0 (lA i) s m
        (Or.inr (by rw [sA_eq]; omega)) (Or.inl (by omega))
      simp only [Nat.add_zero, arr_zero, List.merge_right] at hm hfr
      have hag : AgreeL m (lexec (mergeP (sA i) (2 ^ i) (lA i) 0 (lA i)) s m).2.1 n (i + 1) := by
        refine agreeL_of_frame (lo := lA i) (hi := lA i + 3 * 2 ^ i) hfr ?_
        intro j h1 _
        right; rw [← sA_eq]; exact le_of_lt ((sA_lt_lA_succ i).trans_le (lA_mono h1))
      have hc2 : (c + 1) / 2 = c / 2 := by omega
      have hc3 : (c + 1) % 2 = 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro k
        simp only [viewL, hc3, hc2, hev, if_true, zero_ne_one, if_false, List.nil_append, hm]
        rw [viewL_congr n (i + 1) (c / 2) hag]
      · refine ⟨fun _ => by rw [hm]; exact hX, ?_⟩
        rw [hc2]; exact sortedL_congr n (i + 1) (c / 2) hag hL.2
      · intro x hx
        apply hfr
        rcases hx with hx | hx
        · left; exact hx
        · right
          have := lA_mono (show i + 1 ≤ i + (n + 1) + 1 by omega)
          rw [lA_succ, sA_eq] at this; omega
theorem viewL_zero (m : Mem w) : ∀ n i, viewL m n i 0 = []
  | 0, _ => rfl
  | n + 1, i => by simp [viewL, viewL_zero m n (i + 1)]
theorem sortedL_zero (m : Mem w) : ∀ n i, SortedL m n i 0
  | 0, _ => trivial
  | n + 1, i => ⟨fun h => by simp at h, by simpa using sortedL_zero m n (i + 1)⟩
theorem rep_start (m : Mem w) (lv bB nB : ℕ) (hB : Sorted (arr m bB nB)) :
    Rep m lv 0 bB nB (arr m bB nB) :=
  ⟨⟨sortedL_zero m lv 0, hB⟩, fun k => by simp [dview, viewL_zero]⟩
theorem insW_exec (s : DS w) (m : Mem w) :
    (lexec [insW 0, insW 1, insW 2] s m).1 = s ∧
      (lexec [insW 0, insW 1, insW 2] s m).2.1 = put3 m (sA 0) 0 s.ne := by
  refine ⟨rfl, ?_⟩
  simp only [lexec, insW, put3, id]
  rfl
theorem insert_spec (lv c bB nB : ℕ) (s : DS w) (m : Mem w) (hc : c + 1 < 2 ^ lv)
    (hB : lA (lv + 1) ≤ bB) (hI : DInv m lv c bB nB) :
    DInv (lexec (insertP lv c) s m).2.1 lv (c + 1) bB nB ∧
      (∀ k, (dview (lexec (insertP lv c) s m).2.1 lv (c + 1) bB nB).find? (fk k) =
        (s.ne :: dview m lv c bB nB).find? (fk k)) ∧
      arr (lexec (insertP lv c) s m).2.1 bB nB = arr m bB nB := by
  obtain ⟨e1, e2⟩ := insW_exec s m
  simp only [insertP]
  rw [lexec_mem_append, e1, e2]
  set m0 := put3 m (sA 0) 0 s.ne with hm0
  have h6 : 6 ≤ lA (lv + 1) := lA_mono (i := 1) (by omega)
  have hfr0 : ∀ x, x < sA 0 ∨ sA 0 + 3 ≤ x → m0 x = m x := by
    intro x hx; rw [hm0]; apply put3_out; simpa using hx
  have hag : AgreeL m m0 lv 0 := by
    refine agreeL_of_frame (lo := sA 0) (hi := sA 0 + 3) hfr0 ?_
    intro j _ _
    by_cases hj : j = 0
    · left; rw [hj]
    · right; exact le_trans (by decide) (lA_mono (i := 1) (by omega))
  have hX : arr m0 (sA 0) (2 ^ 0) = [s.ne] := by
    simp only [pow_zero, arr, List.range_one, List.map_cons, List.map_nil]
    rw [hm0, entAt_put3_self]
  have hXs : Sorted (arr m0 (sA 0) (2 ^ 0)) := by rw [hX]; exact List.pairwise_singleton _ _
  obtain ⟨hf, hs, hfr⟩ := insP_spec lv 0 c s m0 hc hXs (sortedL_congr lv 0 c hag hI.1)
  have hBe : arr (lexec (insP lv 0 c) s m0).2.1 bB nB = arr m bB nB := by
    apply arr_congr
    intro x hx _
    rw [hfr x (Or.inr (by simpa using le_trans hB hx)), hfr0 x (Or.inr (by
      have : sA 0 + 3 = 6 := rfl
      omega))]
  refine ⟨⟨hs, by rw [hBe]; exact hI.2⟩, ?_, hBe⟩
  intro k
  simp only [dview]
  rw [find_append, hf k, hBe, hX, ← viewL_congr lv 0 c hag,
    show s.ne :: (viewL m lv 0 c ++ arr m bB nB) = [s.ne] ++ viewL m lv 0 c ++ arr m bB nB from rfl,
    find_append, find_append]
  simp only [find_append]
theorem rep_insert (lv c bB nB : ℕ) (s : DS w) (m : Mem w) (L : List (Ent w))
    (hc : c + 1 < 2 ^ lv) (hB : lA (lv + 1) ≤ bB) (hR : Rep m lv c bB nB L) :
    Rep (lexec (insertP lv c) s m).2.1 lv (c + 1) bB nB (s.ne :: L) := by
  obtain ⟨h1, h2, _⟩ := insert_spec lv c bB nB s m hc hB hR.1
  refine ⟨h1, fun k => ?_⟩
  rw [h2 k, List.find?_cons, List.find?_cons, hR.2 k]
theorem lookL_spec : ∀ (n i c : ℕ) (s : DS w) (m : Mem w), SortedL m n i c →
    (lexec (lookL n i c) s m).2.1 = m ∧ (lexec (lookL n i c) s m).1.key = s.key ∧
      (lexec (lookL n i c) s m).1.res = s.res.or ((viewL m n i c).find? (fk s.key))
  | 0, _, _, s, m, _ => by simp [lookL, lexec, viewL]
  | n + 1, i, c, s, m, hL => by
    have hlen : (if c % 2 = 1 then 2 ^ i else 0) < 2 ^ (i + 1) := by
      split_ifs
      · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      · exact Nat.two_pow_pos _
    have harr : arr m (lA i) (if c % 2 = 1 then 2 ^ i else 0) =
        (if c % 2 = 1 then arr m (lA i) (2 ^ i) else []) := by
      split_ifs <;> rfl
    have hs : Sorted (arr m (lA i) (if c % 2 = 1 then 2 ^ i else 0)) := by
      rw [harr]; split_ifs with h
      · exact hL.1 h
      · exact sorted_nil
    obtain ⟨a1, a2, a3⟩ := srch_spec (lA i) _ (i + 1) m hs hlen s
    simp only [lookL]
    rw [lexec_append]
    simp only
    rw [a1]
    obtain ⟨b1, b2, b3⟩ := lookL_spec n (i + 1) (c / 2)
      (lexec (srch (lA i) (if c % 2 = 1 then 2 ^ i else 0) (i + 1)) s m).1 m hL.2
    refine ⟨b1, by rw [b2, a2], ?_⟩
    rw [b3, a2, a3, harr, Option.or_assoc]
    simp only [viewL, find_append]
    rfl
theorem lookup_spec (lv c bB nB nbB : ℕ) (s : DS w) (m : Mem w) (hI : DInv m lv c bB nB)
    (hnb : nB < 2 ^ nbB) :
    (lexec (lookupP lv c bB nB nbB) s m).2.1 = m ∧
      (lexec (lookupP lv c bB nB nbB) s m).1.res = (dview m lv c bB nB).find? (fk s.key) := by
  simp only [lookupP, lexec]
  rw [lexec_append]
  obtain ⟨a1, a2, a3⟩ := lookL_spec lv 0 c { s with res := none } m hI.1
  simp only
  rw [a1]
  obtain ⟨b1, b2, b3⟩ := srch_spec bB nB nbB m hI.2 hnb (lexec (lookL lv 0 c) { s with res := none } m).1
  refine ⟨b1, ?_⟩
  rw [b3, a3, a2]
  simp only [Option.none_or, dview, find_append]
  rfl
theorem rep_lookup (lv c bB nB nbB : ℕ) (s : DS w) (m : Mem w) (L : List (Ent w))
    (hR : Rep m lv c bB nB L) (hnb : nB < 2 ^ nbB) :
    (lexec (lookupP lv c bB nB nbB) s m).2.1 = m ∧
      (lexec (lookupP lv c bB nB nbB) s m).1.res = L.find? (fk s.key) := by
  obtain ⟨h1, h2⟩ := lookup_spec lv c bB nB nbB s m hR.1 hnb
  exact ⟨h1, by rw [h2, hR.2]⟩
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ} {σ : Type}
def AddrAll (B : ℕ) (p : List (LIns σ w)) : Prop :=
  ∀ s m, ∀ q ∈ (lexec p s m).2.2, q.2.1 < B
theorem addrAll_nil (B : ℕ) : AddrAll B ([] : List (LIns σ w)) := by
  intro s m q hq; simp [lexec] at hq
theorem addrAll_rd {B : ℕ} {a : σ → ℕ} {u : σ → Word w → σ} {p : List (LIns σ w)}
    (ha : ∀ s, a s < B) (hp : AddrAll B p) : AddrAll B (.rd a u :: p) := by
  intro s m q hq
  simp only [lexec, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact ha s
  · exact hp _ _ q hq
theorem addrAll_wr {B : ℕ} {a : σ → ℕ} {v : σ → Word w} {u : σ → σ} {p : List (LIns σ w)}
    (ha : ∀ s, a s < B) (hp : AddrAll B p) : AddrAll B (.wr a v u :: p) := by
  intro s m q hq
  simp only [lexec, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact ha s
  · exact hp _ _ q hq
theorem addrAll_up {B : ℕ} {u : σ → σ} {p : List (LIns σ w)} (hp : AddrAll B p) :
    AddrAll B (.up u :: p) := fun s m q hq => hp (u s) m q hq
theorem addrAll_append {B : ℕ} {p q : List (LIns σ w)} (hp : AddrAll B p) (hq : AddrAll B q) :
    AddrAll B (p ++ q) := by
  intro s m x hx
  rw [lexec_append] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hp s m x hx
  · exact hq _ _ x hx
theorem addrAll_mono {B B' : ℕ} {p : List (LIns σ w)} (hp : AddrAll B p) (hB : B ≤ B') :
    AddrAll B' p := fun s m q hq => (hp s m q hq).trans_le hB
theorem clamp_lt (a la x : ℕ) (c : Fin 3) : a + 3 * min x (la - 1) + c < a + 3 * max la 1 := by
  have := c.isLt; omega
section merge
variable (a la b lb d B : ℕ) (hX : a + 3 * max la 1 ≤ B) (hY : b + 3 * max lb 1 ≤ B)
  (hD : d + 3 * (la + lb) ≤ B)
include hX hY in
theorem rdH_lt (c : Fin 3) (s : DS w) :
    (if s.fl then a + 3 * min s.pos (la - 1) + c else b + 3 * min s.j (lb - 1) + c) < B := by
  split_ifs
  · exact (clamp_lt a la _ c).trans_le hX
  · exact (clamp_lt b lb _ c).trans_le hY
theorem mStep_pj (s : DS w) (m : Mem w) :
    (lexec (mStep a la b lb d) s m).1.pos + (lexec (mStep a la b lb d) s m).1.j = s.pos + s.j + 1 := by
  rw [(mStep_exec a la b lb d s m).2]
  split_ifs <;> simp only [advXs, advYs] <;> omega
include hX hY hD in
theorem mStep_addr (s : DS w) (m : Mem w) (hs : s.pos + s.j < la + lb) :
    ∀ q ∈ (lexec (mStep a la b lb d) s m).2.2, q.2.1 < B := by
  have e : mStep (w := w) a la b lb d = [emitW d la lb 0, emitW d la lb 1, emitW d la lb 2] ++
      [.up (advS la lb), rdH a la b lb 0, rdH a la b lb 1, rdH a la b lb 2] := rfl
  have ht : AddrAll B ([.up (advS la lb), rdH a la b lb 0, rdH a la b lb 1, rdH a la b lb 2] :
      List (LIns (DS w) w)) :=
    addrAll_up (addrAll_rd (rdH_lt a la b lb B hX hY 0) (addrAll_rd (rdH_lt a la b lb B hX hY 1)
      (addrAll_rd (rdH_lt a la b lb B hX hY 2) (addrAll_nil B))))
  rw [e]
  intro q hq
  rw [lexec_append] at hq
  rcases List.mem_append.mp hq with hq | hq
  · simp only [lexec, emitW, id, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only <;> omega
  · exact ht _ _ q hq
include hX hY hD in
theorem mSteps_addr : ∀ (t : ℕ) (s : DS w) (m : Mem w), s.pos + s.j + t ≤ la + lb →
    ∀ q ∈ (lexec (mSteps a la b lb d t) s m).2.2, q.2.1 < B := by
  intro t
  induction t with
  | zero => intro s m _ q hq; simp [mSteps, lexec] at hq
  | succ t ih =>
    intro s m hs q hq
    simp only [mSteps] at hq
    rw [lexec_append] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact mStep_addr a la b lb d B hX hY hD s m (by omega) q hq
    · exact ih _ _ (by rw [mStep_pj]; omega) q hq
include hX hY hD in
theorem mergeP_addr : AddrAll B (mergeP (w := w) a la b lb d) := by
  intro s m q hq
  simp only [mergeP] at hq
  rw [lexec_append] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have hI : AddrAll B (mInit (w := w) a la b lb) :=
      addrAll_up (addrAll_rd (fun _ => (clamp_lt a la _ 0).trans_le hX)
        (addrAll_rd (fun _ => (clamp_lt a la _ 1).trans_le hX)
        (addrAll_rd (fun _ => (clamp_lt a la _ 2).trans_le hX)
        (addrAll_rd (fun _ => (clamp_lt b lb _ 0).trans_le hY)
        (addrAll_rd (fun _ => (clamp_lt b lb _ 1).trans_le hY)
        (addrAll_rd (fun _ => (clamp_lt b lb _ 2).trans_le hY) (addrAll_nil B)))))))
    exact hI s m q hq
  · refine mSteps_addr a la b lb d B hX hY hD _ _ _ (by rw [mInit_exec]; simp) q hq
end merge
theorem two_pow_succ' (i : ℕ) : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; omega
theorem lA_succ' (i : ℕ) : lA (i + 1) = lA i + 6 * 2 ^ i := by
  rw [lA_succ, sA_eq]; ring
theorem copyP_addr (i : ℕ) : AddrAll (lA (i + 1)) (copyP (w := w) i) := by
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have e := lA_succ' i
  refine mergeP_addr _ _ _ _ _ _ ?_ ?_ ?_
  · rw [sA_eq]; simp only [max_eq_left h1]; omega
  · simp; omega
  · omega
theorem insP_addr : ∀ (n i c : ℕ), AddrAll (lA (i + n + 1)) (insP (w := w) n i c)
  | 0, _, _ => addrAll_nil _
  | n + 1, i, c => by
    simp only [insP]
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    split_ifs
    · have ih := insP_addr n (i + 1) (c / 2)
      rw [show i + 1 + n + 1 = i + (n + 1) + 1 by omega] at ih
      refine addrAll_append ?_ ih
      refine addrAll_mono (B := lA (i + 2)) ?_ (lA_mono (by omega))
      have e1 := lA_succ' i
      have e2 := lA_succ' (i + 1)
      rw [show i + 1 + 1 = i + 2 by omega] at e2
      have e3 := two_pow_succ' i
      refine mergeP_addr _ _ _ _ _ _ ?_ ?_ ?_
      · rw [sA_eq]; simp only [max_eq_left h1]; omega
      · simp only [max_eq_left h1]; omega
      · rw [sA_eq]; omega
    · exact addrAll_mono (copyP_addr i) (lA_mono (by omega))
theorem insertP_addr (lv c : ℕ) : AddrAll (lA (lv + 1)) (insertP (w := w) lv c) := by
  have h6 : 6 ≤ lA (lv + 1) := lA_mono (i := 1) (by omega)
  have hw : ∀ k : Fin 3, ∀ s : DS w, sA 0 + (k : ℕ) < lA (lv + 1) := by
    intro k _; have := k.isLt; simp [sA]; omega
  refine addrAll_append (addrAll_wr (hw 0) (addrAll_wr (hw 1) (addrAll_wr (hw 2) (addrAll_nil _))))
    ?_
  simpa using insP_addr lv 0 c
theorem srch_addr (base len nb : ℕ) : AddrAll (base + 3 * max len 1) (srch (w := w) base len nb) := by
  have hp : ∀ b, AddrAll (base + 3 * max len 1) (probes (w := w) base len b) := by
    intro b
    induction b with
    | zero => exact addrAll_nil _
    | succ b ih =>
      exact addrAll_rd (fun s => by simpa using clamp_lt base len (s.pos + 2 ^ b - 1) 0) ih
  refine addrAll_up (addrAll_append (hp nb) ?_)
  exact addrAll_rd (fun _ => clamp_lt base len _ 0) (addrAll_rd (fun _ => clamp_lt base len _ 1)
    (addrAll_rd (fun _ => clamp_lt base len _ 2) (addrAll_nil _)))
theorem lookL_addr : ∀ (n i c : ℕ), AddrAll (lA (i + n)) (lookL (w := w) n i c)
  | 0, _, _ => addrAll_nil _
  | n + 1, i, c => by
    simp only [lookL]
    have ih := lookL_addr n (i + 1) (c / 2)
    rw [show i + 1 + n = i + (n + 1) by omega] at ih
    refine addrAll_append ?_ ih
    refine addrAll_mono (srch_addr _ _ _) ?_
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have e1 := lA_succ' i
    have := lA_mono (show i + 1 ≤ i + (n + 1) by omega)
    split_ifs
    · simp only [max_eq_left h1]; omega
    · simp; omega
theorem lookupP_addr (lv c bB nB nbB : ℕ) (hB : lA lv ≤ bB) :
    AddrAll (bB + 3 * max nB 1) (lookupP (w := w) lv c bB nB nbB) := by
  refine addrAll_up (addrAll_append (addrAll_mono (lookL_addr lv 0 c) ?_) (srch_addr _ _ _))
  simp only [Nat.zero_add]; omega
def seg (S : ℕ → Trace) : List (LIns σ w) → σ → Mem w → ℕ → Hist w
  | [], _, _, _ => []
  | .rd a u :: p, s, m, n0 => (m (a s), S n0) :: seg S p (u s (m (a s))) m (n0 + 1)
  | .wr a v u :: p, s, m, n0 =>
    (m (a s), S n0) :: seg S p (u s) (Function.update m (a s) (v s)) (n0 + 1)
  | .up u :: p, s, m, n0 => seg S p (u s) m n0
theorem aexec_seg (S : ℕ → Trace) : ∀ (p : List (LIns σ w)) (s : σ) (m : Mem w) (n0 : ℕ)
    (rest : List (Word w)),
    aexec p s ((seg S p s m n0).map Prod.fst ++ rest) = ((lexec p s m).1, (lexec p s m).2.2) := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons i p ih =>
    intro s m n0 rest
    cases i with
    | rd a u => simp only [seg, aexec, lexec, List.map_cons, List.cons_append, List.headD_cons,
        List.tail_cons, ih]
    | wr a v u => simp only [seg, aexec, lexec, List.map_cons, List.cons_append, List.tail_cons, ih]
    | up u => simp only [seg, aexec, lexec, ih]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Regmap
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Dict
variable {w : ℕ}
theorem getDS_setDS (r : Regs w 1021) (s : DS w) (hs : DSOk s) (hw : 1 ≤ w) :
    getDS (setDS r s) = s := by
  have : (fun i : Fin 17 => setDS r s (dR i)) = encDS s := by
    funext i
    have hi := i.isLt
    have h1 : 963 ≤ (dR i).val ∧ (dR i).val < 980 :=
      ⟨Nat.le_add_right 963 i, by show 963 + i.val < 980; omega⟩
    have h3 : (⟨(dR i).val - 963, by omega⟩ : Fin 17) = i :=
      Fin.ext (by show 963 + i.val - 963 = i.val; omega)
    show setDS r s (dR i) = encDS s i
    unfold setDS
    rw [dif_pos h1]
    exact congrArg (encDS s) h3
  rw [getDS, this, decDS_encDS s hs hw]
end Headline.Regmap
end
section
set_option autoImplicit false
namespace Headline.GCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap
variable {w : ℕ}
theorem gcnt_lt (r : Regs w 1021) : gcnt r < 2 ^ w * 2 ^ w := by
  unfold gcnt
  have h1 := (r gHi).isLt
  have h2 := (r gLo).isLt
  calc (r gHi).val * 2 ^ w + (r gLo).val < (r gHi).val * 2 ^ w + 2 ^ w := by omega
    _ = ((r gHi).val + 1) * 2 ^ w := by ring
    _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h1
end Headline.GCall
end
section
set_option autoImplicit false
namespace Headline.CCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall
variable {w : ℕ}
theorem sv_succ (sb : ℕ) (r : Regs w 1021) (mem : Mem w) (j : ℕ) (hj : j < 990) :
    Function.update (svMem sb r mem j) (sb + j) (r (wI j)) = svMem sb r mem (j + 1) := by
  funext x
  simp only [svMem, Function.update_apply]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | omega | (subst h1; congr 2; omega)
theorem setLx_wI (r : Regs w 1021) (i j : ℕ) (hj : j < 990) : setLx r i (wI j) = r (wI j) := by
  simp only [setLx]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; rw [wI_val hj] at this; simp [lxR, cR] at this; omega
section loops
variable (N : Machine w 1021) (O : Oracle w) (sb : ℕ) (nxt : Regs w 1021 → Regs w 1021)
  (hw : 990 < 2 ^ w)
include hw in
theorem det_sv (r0 : Regs w 1021) (mem : Mem w)
    (hS : ∀ i ≤ 990, N.step (setLx r0 i) = svOp sb nxt (setLx r0 i)) :
    DetExec N O (setLx r0 0) mem (nxt (setLx r0 990)) (svMem sb r0 mem 990) (svTr sb 990) 991 := by
  have hit : ∀ j < 990, DetExec N O (setLx r0 j) (svMem sb r0 mem j)
      (setLx r0 (j + 1)) (svMem sb r0 mem (j + 1)) [(true, sb + j)] 1 := by
    intro j hj
    have hx := lx_setLx r0 (i := j) (by omega)
    have hst : N.step (setLx r0 j) = .write (sb + j) (r0 (wI j)) (setLx r0 (j + 1)) := by
      rw [hS j (by omega), svOp, if_pos (by omega), hx, setLx_wI r0 j j hj]
      simp only [setLx, Function.update_idem]
    have := DetExec.write (O := O) (m := svMem sb r0 mem j) hst (DetExec.refl _ _)
    rw [sv_succ sb r0 mem j hj] at this
    exact this
  have h1 := DetExec.iter (M := N) (O := O) (fun j => setLx r0 j) (fun j => svMem sb r0 mem j)
    (fun j => [(true, sb + j)]) 1 990 hit
  have hst : N.step (setLx r0 990) = .sample 1 Nat.one_pos (fun _ => nxt (setLx r0 990)) := by
    rw [hS 990 le_rfl, svOp, if_neg (by rw [lx_setLx _ (by omega)]; omega)]
  have h2 := DetExec.skip (O := O) hst (DetExec.refl _ (svMem sb r0 mem 990))
  have h0 : svMem sb r0 mem 0 = mem := by funext x; simp only [svMem]; rw [if_neg (by omega)]
  have := h1.trans h2
  simp only [h0] at this
  refine this.cast ?_ (by norm_num)
  rw [List.append_nil, flatMap_single]; rfl
end loops
theorem rd_setLx (r : Regs w 1021) (i : ℕ) : rd hC9 (setLx r i) = rd hC9 r := by
  funext j
  simp only [rd, setLx]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; have := j.isLt; simp [lxR, cR] at *; omega
theorem svMem_out (sb : ℕ) (r : Regs w 1021) (M : Mem w) (x : ℕ) (hx : x < sb ∨ sb + 990 ≤ x) :
    svMem sb r M 990 x = M x := by
  simp only [svMem]; rw [if_neg (by omega)]
section call
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
noncomputable def ccW (c : GCallS w 990) (sb F : ℕ) (nxt2 : Regs w 1021 → Regs w 1021)
    (rL : Regs w 1021) (mem : Mem w) (f : ℕ) : PMF (Option (Regs w 1021 × Mem w × Trace)) :=
  (c.M.run O f (rd hC9 rL) (view c.base c.Sp mem)).bind fun
    | none => PMF.pure none
    | some (ri, mi, ti) =>
      if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt rL + ti.length ≤ c.C then
        (N.run O F (nxt2 (setLx (gpost c rL ri ti.length) 990))
          (svMem sb (gpost c rL ri ti.length) (merge c.base c.Sp mem mi) 990)).map
          (Machine.appendOut (ldTr sb 990 ++ (relT c.base ti ++ svTr sb 990)))
      else PMF.pure none
include hsel hdep in
theorem ccall_ge (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (hw : 990 < 2 ^ w)
    (sb F f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021) (r0 : Regs w 1021) (mem : Mem w)
    (hL : ∀ i ≤ 990, N.step (setLx (ldW sb r0 mem i) i) = ldOp sb nxt (setLx (ldW sb r0 mem i) i))
    (hselL : sel (nxt (setLx (ldW sb r0 mem 990) 990)) = some c)
    (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
    (hS : ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
      N.step (setLx (gpost c (nxt (setLx (ldW sb r0 mem 990) 990)) ri k) i) =
        svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r0 mem 990) 990)) ri k) i)) :
    LeS (ccW N O c sb F nxt2 (nxt (setLx (ldW sb r0 mem 990) 990)) mem f)
      (N.run O (991 + (f + 1 + (991 + F))) (setLx r0 0) mem) := by
  set rL := nxt (setLx (ldW sb r0 mem 990) 990) with hrL
  rw [run_det (det_ld N O sb nxt hw r0 mem hL)]
  have hge := run_gcall_ge hC9 (le_refl 990) N sel hsel hdep O c hC (991 + F) f rL mem hselL
  have e : ccW N O c sb F nxt2 rL mem f =
      ((c.M.run O f (rd hC9 rL) (view c.base c.Sp mem)).bind (gcontK N O (991 + F) c rL mem)).map
        (Machine.appendOut (ldTr sb 990)) := by
    rw [PMF.map_bind]
    simp only [ccW]
    congr 1; funext o
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp [gcontK, Machine.appendOut, PMF.pure_map]
    · simp only [gcontK]
      split_ifs with hg
      · have h0 : setLx (gpost c rL ri ti.length) 0 = gpost c rL ri ti.length := by
          simp only [setLx, gpost]; rw [← hret]; exact Function.update_eq_self _ _
        have hd := det_sv N O sb nxt2 hw (gpost c rL ri ti.length) (merge c.base c.Sp mem mi)
          (hS ri ti.length)
        rw [h0] at hd
        rw [run_det hd, PMF.map_comp, PMF.map_comp, appendOut_appendOut, appendOut_appendOut,
          List.append_assoc]
      · simp [Machine.appendOut, PMF.pure_map]
  rw [e]
  exact leS_map _ _ hge _
end call
theorem ph_setLx (r : Regs w 1021) (i : ℕ) : setLx r i phR = r phR := by
  simp only [setLx]; rw [Function.update_of_ne (by decide)]
end Headline.CCall
end
section
set_option autoImplicit false
namespace Headline.XLoop
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall
variable {w : ℕ}
noncomputable def glK (G : Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))) :
    GOp w → ℕ → Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))
  | .rd a u, j, r, m => (G (nxL r j (u (getDS r) (m a))) m).map (Machine.appendOut [(false, a)])
  | .wr a v, j, r, m => (G (nxL r j (getDS r)) (Function.update m a (v (getDS r)))).map
      (Machine.appendOut [(true, a)])
  | .nop, j, r, m => G (nxL r j (getDS r)) m
theorem glue_run (N : Machine w 1021) (O : Oracle w) (g : GOp w) (j F : ℕ) (r : Regs w 1021)
    (m : Mem w) (hs : N.step r = glOp g j r) :
    N.run O (1 + F) r m = glK (N.run O F) g j r m := by
  cases g with
  | rd a u =>
    have h := run_det (DetExec.read (O := O) (m := m) hs (DetExec.refl _ m)) F
    rw [show 0 + 1 + F = 1 + F by omega] at h
    exact h
  | wr a v =>
    have h := run_det (DetExec.write (O := O) (m := m) hs (DetExec.refl _ _)) F
    rw [show 0 + 1 + F = 1 + F by omega] at h
    exact h
  | nop =>
    have h := run_det (DetExec.skip (O := O) (m := m) hs (DetExec.refl _ m)) F
    rw [show 0 + 1 + F = 1 + F by omega, appendOut_nil, PMF.map_id] at h
    exact h
theorem glK_mono (G G' : Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace)))
    (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w)
    (h : ∀ s m', LeS (G (nxL r j s) m') (G' (nxL r j s) m')) :
    LeS (glK G g j r m) (glK G' g j r m) := by
  cases g with
  | rd a u => exact leS_map _ _ (h _ _) _
  | wr a v => exact leS_map _ _ (h _ _) _
  | nop => exact h _ _
theorem lx_stab {r r' : Regs w 1021} (h : Stab r r') : lxOf r = lxOf r' := by
  simp only [lxOf]; rw [h lxR (by decide) (by decide) (by decide) (by decide) (by decide)]
theorem stab_setLx_iff (r : Regs w 1021) (i : ℕ) : pcOf (setLx r i) = pcOf r ∧
    mdOf (setLx r i) = mdOf r := by
  simp only [pcOf, mdOf, setLx]
  exact ⟨by rw [Function.update_of_ne (by decide)], by rw [Function.update_of_ne (by decide)]⟩
theorem lx_nxL (r : Regs w 1021) {j : ℕ} (hj : j + 1 < 2 ^ w) (s : DS w) :
    lxOf (nxL r j s) = j + 1 := by
  simp only [nxL, lxOf, setPc]; rw [Function.update_of_ne (by decide)]
  exact lx_setLx _ hj
theorem pc_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : pcOf (nxL r j s) = 0 := by
  simp only [nxL]; exact pc_setPc _ (Nat.two_pow_pos w)
theorem md_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : mdOf (nxL r j s) = mdOf r := by
  simp only [nxL]; rw [md_setPc, (stab_setLx_iff _ _).2, md_setDS]
theorem lx_ext (r : Regs w 1021) (x : Regs w 960) : lxOf (ext r x) = lxOf r := by
  simp only [lxOf]; rw [ext_hi r x lxR (by decide)]
section loop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w) (F : ℕ)
noncomputable def lpW : ℕ → ℕ → Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))
  | 0, _, r, mem => N.run O F r mem
  | k + 1, j, r, mem =>
    (pexec MP O fP NP hNP (q j) (getDS r) (rd hP r) (view base Sp mem)).bind
      (dkG base Sp C (fun r' m' => glK (lpW k (j + 1)) (g j) j r' m') (q j) r mem)
def lfuel : ℕ → ℕ → ℕ
  | 0, _ => F
  | k + 1, j => dfuel (1 + lfuel k (j + 1)) fP (q j)
variable (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP base Sp C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
include hInP hInX in
theorem inP_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) (h : InP r) : InP (nxL r j s) := by
  simp only [nxL]
  exact hInP _ _ (stab_setPc _ _) (hInX _ _ (hInP _ _ (stab_setDS _ _) h))
include hInP hInX hst hgl hw hlen hn hC hI in
theorem loop_ge : ∀ (k j : ℕ) (r : Regs w 1021) (mem : Mem w), j + k = n → InP r → lxOf r = j →
    pcOf r = 0 → mdOf r = 0 →
    LeS (lpW N O fP MP base Sp C NP hNP q g F k j r mem) (N.run O (lfuel fP q F k j) r mem) := by
  intro k
  induction k with
  | zero => intro j r mem _ _ _ _ _; exact leS_refl _
  | succ k ih =>
    intro j r mem hjk hP hx hpc hm
    have hj : j < n := by omega
    have hD := dop_ge_pexec N O (1 + lfuel fP q F k (j + 1)) fP MP base Sp C NP hNP (q j)
      (fun r => InP r ∧ lxOf r = j)
      (fun r r' hs h => ⟨hInP r r' hs h.1, (lx_stab hs).trans h.2⟩)
      (fun r h1 h2 => hst j r hj h1.1 h1.2 h2) hw (hlen j hj) hC (q j) r mem ⟨hP, hx⟩ hm
      (by rw [hpc]; rfl) (hI j hj _ (bd_getDS r))
    refine leS_trans ?_ hD
    rw [dk_eq]
    simp only [lpW]
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨rP, mP, hs⟩
    · exact leS_refl _
    · simp only [dkG]
      split_ifs
      · refine leS_map _ _ ?_ _
        obtain ⟨d1, d2, d3⟩ := dctl_props (q j) r hs (by rw [hpc]; simpa using hlen j hj)
        set r' := ext (dctl (q j) r hs) rP
        have e1 : InP r' := hInP _ _ (stab_ext _ _) (hInP _ _ d1 hP)
        have e2 : lxOf r' = j := by rw [lx_ext, lx_stab d1, hx]
        have e3 : pcOf r' = (q j).length := by rw [pc_ext, d2, hpc, Nat.zero_add]
        have e4 : mdOf r' = 0 := by rw [md_ext]; exact d3 hm
        rw [glue_run N O (g j) j _ r' _ (hgl j r' hj e1 e2 e3 e4)]
        refine glK_mono _ _ (g j) j r' _ fun s m' => ?_
        exact ih (j + 1) _ m' (by omega) (inP_nxL InP hInP hInX r' j s e1)
          (lx_nxL r' (by omega) s) (pc_nxL r' j s) (by rw [md_nxL, e4])
      · exact leS_refl _
end loop
theorem allSt_qX (a0 j : ℕ) (s : DS w) (h : Bd (2 ^ w - 1) s) :
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (qX a0 j) s :=
  ⟨h, fun _ => h⟩
theorem allSt_qB (bB j : ℕ) (s : DS w) (h : Bd (2 ^ w - 1) s) :
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (qB bB j) s := by
  cases j with
  | zero => exact h
  | succ j => exact ⟨h, h⟩
end Headline.XLoop
end
section
set_option autoImplicit false
namespace Headline.Flat
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop
variable {w : ℕ}
theorem bd_lt : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
theorem getDS_dctl (hw : 1 ≤ w) : ∀ (q : List (LIns (DS w) w)) (R : Regs w 1021) (hs : Hist w),
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) q (getDS R) →
      getDS (dctl q R hs) = (aexec q (getDS R) (hs.map Prod.fst)).1 := by
  intro q
  induction q with
  | nil => intros; rfl
  | cons i q ih =>
    intro R hs h
    have hh : (hs.map Prod.fst).headD (Word.zero w) = (hs.headD (Word.zero w, [])).1 := by
      cases hs <;> rfl
    have ht : (hs.map Prod.fst).tail = hs.tail.map Prod.fst := by
      cases hs <;> rfl
    cases i with
    | up u =>
      have e : getDS (setPc (setDS R (u (getDS R))) (pcOf R + 1)) = u (getDS R) := by
        rw [getDS_setPc, getDS_setDS']
        exact nrm_eq_of_bd bd_lt hw _ (allSt_head _ _ h.2)
      simp only [dctl, aexec]
      rw [ih _ _ (by rw [e]; exact h.2), e]
    | rd a u =>
      have e : getDS (dstepR R (u (getDS R) (hs.headD (Word.zero w, [])).1)
          (gcnt R + (hs.headD (Word.zero w, [])).2.length) (pcOf R + 1)) =
          u (getDS R) (hs.headD (Word.zero w, [])).1 := by
        rw [getDS_dstepR]; exact nrm_eq_of_bd bd_lt hw _ (allSt_head _ _ (h.2 _))
      simp only [dctl, aexec]
      rw [ih _ _ (by rw [e]; exact h.2 _), e, hh, ht]
    | wr a v u =>
      have e : getDS (dstepR R (u (getDS R))
          (gcnt R + (hs.headD (Word.zero w, [])).2.length) (pcOf R + 1)) = u (getDS R) := by
        rw [getDS_dstepR]; exact nrm_eq_of_bd bd_lt hw _ (allSt_head _ _ h.2)
      simp only [dctl, aexec]
      rw [ih _ _ (by rw [e]; exact h.2), e, ht]
theorem getDS_setLx (r : Regs w 1021) (i : ℕ) : getDS (setLx r i) = getDS r :=
  getDS_upd _ _ _ (by decide)
theorem getDS_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : getDS (nxL r j s) = nrm s := by
  simp only [nxL]; rw [getDS_setPc, getDS_setLx, getDS_setDS']; rfl
end Headline.Flat
end
section
set_option autoImplicit false
namespace Headline.BCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.CCall
variable {w : ℕ}
theorem z_succ (r : Regs w 1021) (j : ℕ) (hj : j < 990) :
    setLx (Function.update (setLx (zW r j) j) (wI j) (Word.zero w)) (j + 1) =
      setLx (zW r (j + 1)) (j + 1) :=
  ld_succ 0 r (fun _ => Word.zero w) j hj
section zloop
variable (N : Machine w 1021) (O : Oracle w) (nxt : Regs w 1021 → Regs w 1021) (hw : 990 < 2 ^ w)
include hw in
theorem det_z (r0 : Regs w 1021) (mem : Mem w)
    (hZ : ∀ i ≤ 990, N.step (setLx (zW r0 i) i) = zOp nxt (setLx (zW r0 i) i)) :
    DetExec N O (setLx r0 0) mem (nxt (setLx (zW r0 990) 990)) mem [] 991 := by
  have hit : ∀ j < 990, DetExec N O (setLx (zW r0 j) j) mem
      (setLx (zW r0 (j + 1)) (j + 1)) mem [] 1 := by
    intro j hj
    have hx := lx_setLx (zW r0 j) (i := j) (by omega)
    have hst : N.step (setLx (zW r0 j) j) = .sample 1 Nat.one_pos
        (fun _ => setLx (Function.update (setLx (zW r0 j) j) (wI j) (Word.zero w)) (j + 1)) := by
      rw [hZ j (by omega), zOp, if_pos (by omega), hx]
    have := DetExec.skip (O := O) hst (DetExec.refl _ mem)
    rw [z_succ r0 j hj] at this
    exact this
  have h1 := DetExec.iter (M := N) (O := O) (fun j => setLx (zW r0 j) j) (fun _ => mem)
    (fun _ => []) 1 990 hit
  have hst : N.step (setLx (zW r0 990) 990) =
      .sample 1 Nat.one_pos (fun _ => nxt (setLx (zW r0 990) 990)) := by
    rw [hZ 990 le_rfl, zOp, if_neg (by rw [lx_setLx _ (by omega)]; omega)]
  have h2 := DetExec.skip (O := O) hst (DetExec.refl _ mem)
  have := h1.trans h2
  have e0 : zW r0 0 = r0 := ldW_zero 0 r0 _
  simp only [e0] at this
  refine this.cast ?_ (by norm_num)
  simp
end zloop
end Headline.BCall
end
section
namespace PerfORAM
open OblivRAM OblivRAMLib
variable {w K : ℕ}
def prependOut (t : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t ++ x.2.2)
theorem prependOut_nil : (prependOut (w := w) (K := K) []) = id := by
  funext x; cases x <;> simp [prependOut]
theorem prependOut_append (t1 t2 : Trace) :
    (prependOut (w := w) (K := K) t1) ∘ prependOut t2 = prependOut (t1 ++ t2) := by
  funext x; cases x <;> simp [prependOut]
theorem _root_.OblivRAMLib.DetExec.run_prefix {M : Machine w K} {O : Oracle w} {r m r' m' t k}
    (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (k + f) r m = (M.run O f r' m').map (prependOut t) := by
  induction h with
  | refl r m => intro f; simp [prependOut_nil, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
end PerfORAM
end
section
namespace PerfORAM.EmbedR
open OblivRAM OblivRAMLib
variable {w : ℕ}
def KeptR (i : Fin (1021 + 3)) : Prop := ¬ Scratch i ∧ i ≠ iG ∧ i ≠ iGh
instance instNeZeroNatMWord_solutions (g : G w) : NeZero g.m := ⟨g.m_pos.ne'⟩
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem vReg_val {j : ℕ} (hj : j < 1021) : (vReg j).val = 3 + j := by
  simp [vReg, Nat.mod_eq_of_lt (show 3 + j < 1024 by omega)]
theorem vReg_scratch {j : ℕ} (hj : j < 512) : Scratch (vReg j) := by
  left; rw [vReg_val (by omega)]; omega
theorem vReg_ne_J {j : ℕ} (hj : j < 512) : vReg j ≠ iJ := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iJ] at this; omega
theorem vReg_ne_R {j : ℕ} (hj : j < 512) : vReg j ≠ iR := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iR] at this; omega
theorem vReg_ne_G {j : ℕ} (hj : j < 512) : vReg j ≠ iG := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iG] at this; omega
theorem vReg_ne_Gh {j : ℕ} (hj : j < 512) : vReg j ≠ iGh := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iGh] at this; omega
theorem vReg_inj {i j : ℕ} (hi : i < 512) (hj : j < 512) (h : vReg i = vReg j) : i = j := by
  have := congrArg Fin.val h; rw [vReg_val (by omega), vReg_val (by omega)] at this; omega
theorem kept_ne_scratch {i j : Fin (1021 + 3)} (hi : KeptR i) (hj : Scratch j) : i ≠ j := by
  rintro rfl; exact hi.1 hj
theorem idx_upd (r : Rg w) (i : Fin (1021 + 3)) (v : Word w) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    idx (Function.update r i v) = idx r := by
  unfold idx; rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
theorem scratch_ne_G {i : Fin (1021 + 3)} (h : Scratch i) : i ≠ iG := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iG] at h
  · decide
  · decide
theorem scratch_ne_Gh {i : Fin (1021 + 3)} (h : Scratch i) : i ≠ iGh := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iGh] at h
  · decide
  · decide
theorem idx_setIdx (r : Rg w) (n : ℕ) (hn : n < 2 ^ w * 2 ^ w) : idx (setIdx r n) = n := by
  unfold idx setIdx
  rw [Function.update_self, Function.update_of_ne (by decide : iG ≠ iGh), Function.update_self]
  rw [ofNat_val (Nat.mod_lt _ (Nat.two_pow_pos w)), ofNat_val (Nat.div_lt_of_lt_mul hn)]
  exact Nat.div_add_mod' n (2 ^ w)
theorem setIdx_idx (r : Rg w) : setIdx r (idx r) = r := by
  have hlt : (r iG).val < 2 ^ w := (r iG).isLt
  have h1 : idx r % 2 ^ w = (r iG).val := by unfold idx; rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hlt
  have h2 : idx r / 2 ^ w = (r iGh).val := by
    unfold idx; rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt, add_zero]
  funext i
  unfold setIdx
  by_cases hi : i = iGh
  · subst hi; rw [Function.update_self, h2]; exact Fin.ext (ofNat_val (r iGh).isLt)
  · rw [Function.update_of_ne hi]
    by_cases hi' : i = iG
    · subst hi'; rw [Function.update_self, h1]; exact Fin.ext (ofNat_val hlt)
    · rw [Function.update_of_ne hi']
theorem setIdx_setIdx (r : Rg w) (a b : ℕ) : setIdx (setIdx r a) b = setIdx r b := by
  funext i; unfold setIdx
  by_cases hi : i = iGh
  · subst hi; simp
  · by_cases hi' : i = iG
    · subst hi'; simp [Function.update_of_ne (by decide : iG ≠ iGh)]
    · simp [Function.update_of_ne hi, Function.update_of_ne hi']
theorem setIdx_kept (r : Rg w) (n : ℕ) (i : Fin (1021 + 3)) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    setIdx r n i = r i := by
  unfold setIdx; rw [Function.update_of_ne h2, Function.update_of_ne h1]
def Clean (r : Rg w) : Prop := ∀ i, Scratch i → r i = Word.zero w
noncomputable def memW (g : G w) (mem : Mem w) (ρ : Fin g.m) : ℕ → Mem w
  | 0 => mem
  | j + 1 => if h : j < g.k then
      Function.update (memW g mem ρ j) (g.addr ⟨j, h⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, h⟩)
    else memW g mem ρ j
theorem memW_apply (g : G w) (mem : Mem w) (ρ : Fin g.m) :
    ∀ j ≤ g.k, ∀ a, memW g mem ρ j a =
      if h : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a then
        g.f (fun i => mem (g.addr i)) ρ (Classical.choose h) else mem a := by
  intro j
  induction j with
  | zero => intro _ a; simp [memW]
  | succ j ih =>
    intro hj a
    simp only [memW, dif_pos (show j < g.k by omega)]
    by_cases ha : g.addr ⟨j, by omega⟩ = a
    · subst ha
      rw [Function.update_self]
      have hex : ∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = g.addr ⟨j, by omega⟩ :=
        ⟨⟨j, by omega⟩, by simp, rfl⟩
      rw [dif_pos hex]
      have := (Classical.choose_spec hex).2
      rw [g.addr_inj this]
    · rw [Function.update_of_ne (Ne.symm ha), ih (by omega) a]
      have hiff : (∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a) ↔
          (∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = a) := by
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          refine ⟨i, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply ha; rw [← h]; congr 1; exact Fin.ext hi.symm
      by_cases hex : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a
      · rw [dif_pos hex, dif_pos (hiff.mp hex)]
        congr 1
        exact g.addr_inj ((Classical.choose_spec hex).2.trans (Classical.choose_spec (hiff.mp hex)).2.symm)
      · rw [dif_neg hex, dif_neg (fun h => hex (hiff.mpr h))]
theorem memW_full (g : G w) (mem : Mem w) (ρ : Fin g.m) : memW g mem ρ g.k = g.apply mem ρ := by
  funext a
  rw [memW_apply g mem ρ g.k le_rfl a]
  unfold OblivCircuit.Gate.apply
  have hiff : (∃ i : Fin g.k, (i : ℕ) < g.k ∧ g.addr i = a) ↔ (∃ i, g.addr i = a) :=
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  by_cases hex : ∃ i, g.addr i = a
  · rw [dif_pos (hiff.mpr hex), dif_pos hex]
    congr 1
    exact g.addr_inj ((Classical.choose_spec (hiff.mpr hex)).2.trans (Classical.choose_spec hex).symm)
  · rw [dif_neg (fun h => hex (hiff.mp h)), dif_neg hex]
section run
variable (c : Circ w) (M : Machine w 1021) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)
include hQ hM in
theorem gate_run (g : G w) (gi : ℕ) (hg : gateAt c gi = some g) (hk : g.k ≤ 512)
    (hm : g.m ≤ 2 ^ w) (h2k : 2 * g.k + 2 < 2 ^ w) (_hgi : gi + 1 < 2 ^ w * 2 ^ w)
    (r : Rg w) (mem : Mem w) (hQr : Q r) (hC : Clean r) (hG : idx r = gi) :
    ∀ f, M.run O (2 * g.k + 2 + f) r mem =
      (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
        (M.run O f (setIdx r (gi + 1)) (g.apply mem ρ)).map (prependOut (gateTrace g)) := by
  have hJGh : iJ ≠ iGh := by decide
  have hJG : iJ ≠ iG := by decide
  have hRG : iR ≠ iG := by decide
  have hRGh : iR ≠ iGh := by decide
  have hRJ : iR ≠ iJ := by decide
  have hgn : gateAt c gi ≠ none := by rw [hg]; simp
  have hJ0 : (r iJ).val = 0 := by rw [hC iJ (Or.inr (Or.inr rfl))]; rfl
  have hread : ∀ j ≤ g.k, ∃ rj, DetExec M O r mem rj mem
      ((List.range j).map (fun i => (false, addrN g i))) j ∧ idx rj = gi ∧ (rj iJ).val = j ∧
      (∀ i < j, rj (vReg i) = mem (addrN g i)) ∧ (∀ i, i ≠ iJ → (∀ i' < j, i ≠ vReg i') → rj i = r i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨r, by simpa using DetExec.refl _ _, hG, hJ0, fun i hi => by omega,
        fun _ _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV, hKp⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => hKp i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
      have hs : M.step rj = .read (g.addr ⟨j, by omega⟩)
          (fun v => Function.update (Function.update rj (vReg j) v) iJ (Word.ofNat w (j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hj' : (rj iJ).val < g.k := by omega
        simp only [embedStep, hG', hg, dif_pos hj']
        simp only [hJ']
      refine ⟨_, (hex.trans (DetExec.read hs (DetExec.refl _ _))).cast ?_ rfl, ?_, ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ (vReg_ne_G (by omega)) (vReg_ne_Gh (by omega)), hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi
        rw [Function.update_of_ne (vReg_ne_J (by omega))]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; simp [addrN, show i < g.k by omega]
        · rw [Function.update_of_ne, hV i (by omega)]
          intro h; exact hij (vReg_inj (by omega) (by omega) h)
      · intro i hi1 hi2
        rw [Function.update_of_ne hi1, Function.update_of_ne (hi2 j (by omega)),
          hKp i hi1 (fun i' hi' => hi2 i' (by omega))]
  obtain ⟨rk, hexk, hGk, hJk, hVk, hKk⟩ := hread g.k le_rfl
  have hQk : Q rk := hQ r rk (fun i hi => hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
    (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
  have hsamp : M.step rk = .sample g.m g.m_pos (fun ρ => Function.update (Function.update rk iR
      (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))) := by
    rw [hM rk hQk (by rw [hGk]; exact hgn)]
    simp only [embedStep, hGk, hg, dif_neg (show ¬ (rk iJ).val < g.k by omega), dif_pos hJk]
  intro f
  rw [show 2 * g.k + 2 + f = g.k + ((g.k + 1 + f) + 1) by omega, hexk.run_prefix,
    Machine.run_succ_sample M O _ _ _ hsamp, PMF.map_bind]
  congr 1; funext ρ
  set r0 := Function.update (Function.update rk iR (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))
    with hr0
  have hrho : rhoOf g r0 = ρ := by
    unfold rhoOf
    have : (r0 iR).val = ρ.val := by
      rw [hr0, Function.update_of_ne hRJ, Function.update_self]; exact ofNat_val (lt_of_lt_of_le ρ.isLt hm)
    rw [dif_pos (by rw [this]; exact ρ.isLt)]; exact Fin.ext this
  have hwrite : ∀ j ≤ g.k, ∃ r', DetExec M O r0 mem r' (memW g mem ρ j)
      ((List.range j).map (fun i => (true, addrN g i))) j ∧ idx r' = gi ∧
      (r' iJ).val = g.k + 1 + j ∧ ∀ i, i ≠ iJ → r' i = r0 i := by
    intro j
    induction j with
    | zero => intro _; refine ⟨r0, by simpa [memW] using DetExec.refl _ _, ?_, ?_, fun _ _ => rfl⟩
              · rw [hr0, idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ hRG hRGh, hGk]
              · rw [hr0, Function.update_self]; exact ofNat_val (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => by
        rw [hV i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
          hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
            (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
      have hvals : vals rj g.k = fun i => mem (g.addr i) := by
        funext i; simp only [vals]
        rw [hV _ (vReg_ne_J (by omega)), hr0, Function.update_of_ne (vReg_ne_J (by omega)),
          Function.update_of_ne (vReg_ne_R (by omega)), hVk i i.isLt]; simp [addrN]
      have hrj : rhoOf g rj = ρ := by
        rw [← hrho]; unfold rhoOf; rw [hV iR hRJ]
      have hs : M.step rj = .write (g.addr ⟨j, by omega⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩)
          (Function.update rj iJ (Word.ofNat w (g.k + 1 + j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hfin : (⟨(rj iJ).val - g.k - 1, by omega⟩ : Fin g.k) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
        simp only [embedStep, hG', hg, dif_neg (show ¬ (rj iJ).val < g.k by omega),
          dif_neg (show ¬ (rj iJ).val = g.k by omega), dif_pos (show (rj iJ).val < 2 * g.k + 1 by omega)]
        rw [hfin, hvals, hrj, hJ']
      have hm' : memW g mem ρ (j + 1) = Function.update (memW g mem ρ j) (g.addr ⟨j, by omega⟩)
          (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩) := by
        simp [memW, show j < g.k by omega]
      rw [hm']
      refine ⟨_, (hex.trans (DetExec.write hs (DetExec.refl _ _))).cast ?_ (by omega), ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi; rw [Function.update_of_ne hi, hV i hi]
  obtain ⟨rw', hexw, hGw, hJw, hKw⟩ := hwrite g.k le_rfl
  have hQw : Q rw' := hQ r rw' (fun i hi => by
    rw [hKw i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
      hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
  have hskip : M.step rw' = .sample 1 Nat.one_pos (fun _ => advance rw') := by
    rw [hM rw' hQw (by rw [hGw]; exact hgn)]
    simp only [embedStep, hGw, hg, dif_neg (show ¬ (rw' iJ).val < g.k by omega),
      dif_neg (show ¬ (rw' iJ).val = g.k by omega), dif_neg (show ¬ (rw' iJ).val < 2 * g.k + 1 by omega)]
  have hadv : advance rw' = setIdx r (gi + 1) := by
    funext i
    unfold advance
    by_cases hs : Scratch i
    · rw [if_pos hs, setIdx_kept _ _ _ (scratch_ne_G hs) (scratch_ne_Gh hs), hC i hs]
    · rw [if_neg hs, hGw]
      by_cases h1 : i = iG
      · subst h1; unfold setIdx; rw [Function.update_of_ne (by decide), Function.update_self,
          Function.update_of_ne (by decide), Function.update_self]
      · by_cases h2 : i = iGh
        · subst h2; unfold setIdx; rw [Function.update_self, Function.update_self]
        · rw [setIdx_kept _ _ _ h1 h2, setIdx_kept _ _ _ h1 h2, hKw i (fun e => hs (Or.inr (Or.inr e))),
            hr0, Function.update_of_ne (fun e => hs (Or.inr (Or.inr e))),
            Function.update_of_ne (fun e => hs (Or.inr (Or.inl e))),
            hKk i (fun e => hs (Or.inr (Or.inr e))) (fun i' hi' e => hs (e ▸ vReg_scratch (by omega)))]
  rw [show g.k + 1 + f = g.k + (f + 1) by omega, hexw.run_prefix, Machine.run_succ_skip M O _ _ _ hskip, hadv, memW_full, PMF.map_comp,
    prependOut_append]
  rfl
include hQ hM in
theorem circuit_run (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w) :
    ∀ n gi (r : Rg w) (mem : Mem w) (d : Circ w), gi + n = c.length → c.drop gi = d →
      Q r → Clean r → idx r = gi → ∀ f,
      M.run O (2 * OblivCircuit.Circuit.cost d + 2 * d.length + f) r mem =
        (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d)).bind fun t =>
          (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run d t mem)).map
            (prependOut (circTrace d)) := by
  intro n
  induction n with
  | zero =>
    intro gi r mem d hn hd hQr hC hG f
    have : d = [] := by rw [← hd]; simp; omega
    subst this
    have hr : setIdx r c.length = r := by rw [← hn, add_zero, ← hG, setIdx_idx]
    simp only [OblivCircuit.Circuit.cost, List.map_nil, List.sum_nil, List.length_nil, mul_zero,
      zero_add, hr, circTrace, List.flatMap_nil, prependOut_nil, PMF.map_id]
    exact (PMF.bind_const _ _).symm
  | succ n ih =>
    intro gi r mem d hn hd hQr hC hG f
    obtain ⟨g, d', rfl⟩ : ∃ g d', d = g :: d' := by
      cases d with
      | nil => exfalso; have := congrArg List.length hd; simp at this; omega
      | cons g d' => exact ⟨g, d', rfl⟩
    have hgmem : g ∈ c := List.mem_of_mem_drop (by rw [hd]; simp)
    have hg : gateAt c gi = some g := by simp [gateAt, hd]
    have hd' : c.drop (gi + 1) = d' := by rw [← List.drop_drop, hd]; rfl
    have hcost : 2 * OblivCircuit.Circuit.cost (g :: d') + 2 * (g :: d').length + f =
        2 * g.k + 2 + (2 * OblivCircuit.Circuit.cost d' + 2 * d'.length + f) := by
      simp [OblivCircuit.Circuit.cost]; ring
    rw [hcost, gate_run c M O Q hQ hM g gi hg (hk g hgmem) (hm g hgmem) (h2k g hgmem) (by omega)
      r mem hQr hC hG]
    have hQ' : Q (setIdx r (gi + 1)) := hQ r _ (fun i hi => setIdx_kept _ _ _ hi.2.1 hi.2.2) hQr
    have hC' : Clean (setIdx r (gi + 1)) := fun i hi => by
      rw [setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]; exact hC i hi
    have hG' : idx (setIdx r (gi + 1)) = gi + 1 := idx_setIdx _ _ (by omega)
    simp_rw [ih (gi + 1) _ _ d' (by omega) hd' hQ' hC' hG' f, setIdx_setIdx]
    have hu : ∀ {β : Type} (F : Fin g.m × OblivCircuit.Circuit.Tape d' → PMF β),
        (PMF.uniformOfFintype (Fin g.m × OblivCircuit.Circuit.Tape d')).bind F =
          (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
            (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d')).bind fun t => F (ρ, t) := by
      intro β F
      rw [uniform_prod, PMF.bind_bind]
      congr 1; funext ρ; rw [PMF.bind_map]; rfl
    rw [eq_comm]
    refine (hu (fun t => PMF.map (prependOut (circTrace (g :: d')))
      (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run (g :: d') t mem)))).trans ?_
    congr 1; funext ρ
    rw [PMF.map_bind]
    congr 1; funext t
    rw [PMF.map_comp, prependOut_append]
    rfl
end run
end PerfORAM.EmbedR
end
section
set_option autoImplicit false
namespace Headline.CPhase
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe Headline.Regmap Headline.GCall Headline.CCall Headline.BCall PerfORAM.EmbedR
variable {w : ℕ}
theorem kept_cR (i : ℕ) (h : i < 27) : KeptR (cR i h) := by
  have hc : (cR i h : Fin (1021 + 3)).val = 993 + i := rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro (h1 | h1 | h1)
    · rw [hc] at h1; omega
    · have := congrArg Fin.val h1; rw [hc, show (iR : Fin (1021 + 3)).val = 1020 from rfl] at this
      omega
    · have := congrArg Fin.val h1; rw [hc, show (iJ : Fin (1021 + 3)).val = 1022 from rfl] at this
      omega
  · intro h1; have := congrArg Fin.val h1
    rw [hc, show (iG : Fin (1021 + 3)).val = 1023 from rfl] at this; omega
  · intro h1; have := congrArg Fin.val h1
    rw [hc, show (iGh : Fin (1021 + 3)).val = 1021 from rfl] at this; omega
theorem idx_cpre (r : Regs w 1021) : idx (cpre r) = 0 :=
  idx_setIdx _ _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w))
theorem zW_win (r : Regs w 1021) (i : Fin (1021 + 3)) (h1 : 3 ≤ i.val) (h2 : i.val < 993) :
    zW r 990 i = Word.zero w := by
  simp only [zW, ldW]; rw [if_pos ⟨h1, by omega⟩]
theorem clean_cpre_zW (r : Regs w 1021) (k : ℕ) : Clean (cpre (setLx (zW r 990) k)) := by
  intro i hi
  rw [cpre, setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]
  rcases hi with h | h | h
  · rw [Function.update_of_ne (by rintro rfl; simp [iJ] at h),
      Function.update_of_ne (by rintro rfl; simp [iR] at h)]
    simp only [setLx]
    rw [Function.update_of_ne (by rintro rfl; simp [lxR, cR] at h)]
    exact zW_win r i h.1 (by omega)
  · subst h; rw [Function.update_of_ne (by decide), Function.update_self]
  · subst h; rw [Function.update_self]
theorem cpre_kept (r : Regs w 1021) (i : Fin (1021 + 3)) (h : KeptR i) : cpre r i = r i := by
  rw [cpre, setIdx_kept _ _ _ h.2.1 h.2.2, Function.update_of_ne (fun e => h.1 (Or.inr (Or.inr e))),
    Function.update_of_ne (fun e => h.1 (Or.inr (Or.inl e)))]
section run
variable (c : Circ w) (N : Machine w 1021) (O : Oracle w) (Q : Regs w 1021 → Prop)
  (hQ : ∀ r r' : Regs w 1021, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → N.step r = embedStep c r)
  (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
  (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
include hQ hM hlen hk hm h2k in
theorem cphase_run (r0 rC : Regs w 1021) (mem : Mem w) (kpre : ℕ) (tpre : Trace)
    (hpre : DetExec N O r0 mem rC mem tpre kpre) (hQr : Q rC) (hCl : Clean rC) (hG : idx rC = 0)
    (f : ℕ) :
    N.run O (kpre + (2 * OblivCircuit.Circuit.cost c + 2 * c.length + f)) r0 mem =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape c)).bind fun t =>
        (N.run O f (setIdx rC c.length) (OblivCircuit.Circuit.run c t mem)).map
          (Machine.appendOut (tpre ++ circTrace c)) := by
  rw [run_det hpre, circuit_run c N O Q hQ hM hlen hk hm h2k c.length 0 rC mem c (by omega)
    List.drop_zero hQr hCl hG f, PMF.map_bind]
  congr 1; funext t
  rw [PMF.map_comp, ← appendOut_appendOut]
  rfl
end run
end Headline.CPhase
end
section
set_option autoImplicit false
namespace Headline.Seg
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat
variable {w : ℕ}
section circ
open PerfORAM.EmbedR
noncomputable def PhS.circ (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop)
    (c : Circ w) (Qc : Regs w 1021 → Prop)
    (hQc : ∀ r r' : Regs w 1021, (∀ i, KeptR i → r' i = r i) → Qc r → Qc r')
    (hM : ∀ r, Qc r → gateAt c (idx r) ≠ none → N.step r = embedStep c r)
    (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
    (kpre : ℕ) (d : Regs w 1021 → Mem w → Regs w 1021 × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 m (d r m).2 kpre)
    (hdQ : ∀ r m, P r → Qc (d r m).1 ∧ Clean (d r m).1 ∧ idx (d r m).1 = 0)
    (hQ : ∀ r m, P r → Q (setIdx (d r m).1 c.length)) : PhS N O P Q where
  W G r m := (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape c)).bind fun t =>
    (G (setIdx (d r m).1 c.length) (OblivCircuit.Circuit.run c t m)).map
      (Machine.appendOut ((d r m).2 ++ circTrace c))
  k := kpre + (2 * OblivCircuit.Circuit.cost c + 2 * c.length)
  mono G G' h r m hp := leS_bind _ _ _ fun t => leS_map _ _ (h _ _ (hQ r m hp)) _
  dom F r m hp := by
    rw [Nat.add_assoc, CPhase.cphase_run c N O Qc hQc hM hlen hk hm h2k r (d r m).1 m kpre
      (d r m).2 (hd r m hp) (hdQ r m hp).1 (hdQ r m hp).2.1 (hdQ r m hp).2.2 F]
    exact leS_refl _
end circ
section loop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
noncomputable def lpWG (G : Cont w) : ℕ → ℕ → Cont w
  | 0, _, r, mem => G r mem
  | k + 1, j, r, mem =>
    (pexec MP O fP NP hNP (q j) (getDS r) (rd hP r) (view base Sp mem)).bind
      (dkG base Sp C (fun r' m' => glK (lpWG G k (j + 1)) (g j) j r' m') (q j) r mem)
theorem lpW_eq (F : ℕ) : ∀ (k j : ℕ) (r : Regs w 1021) (mem : Mem w),
    lpW N O fP MP base Sp C NP hNP q g F k j r mem =
      lpWG O fP MP base Sp C NP hNP q g (N.run O F) k j r mem := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro j r mem
    simp only [lpW, lpWG]
    rw [show lpW N O fP MP base Sp C NP hNP q g F k (j + 1) =
      lpWG O fP MP base Sp C NP hNP q g (N.run O F) k (j + 1) from
        funext fun r => funext fun m => ih (j + 1) r m]
theorem lfuel_add (F : ℕ) : ∀ (k j : ℕ), lfuel fP q F k j = lfuel fP q 0 k j + F := by
  intro k
  induction k with
  | zero => intro j; simp [lfuel]
  | succ k ih =>
    intro j
    simp only [lfuel]
    rw [dfuel_add fP (1 + lfuel fP q F k (j + 1)), dfuel_add fP (1 + lfuel fP q 0 k (j + 1)), ih]
    omega
variable (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
def LoopEnd (r : Regs w 1021) : Prop := InP r ∧ lxOf r = n ∧ pcOf r = 0 ∧ mdOf r = 0
include hInP hInX hlen hn in
theorem lpWG_mono (G G' : Cont w) (hG : ∀ r m, LoopEnd n InP r → LeS (G r m) (G' r m)) :
    ∀ (k j : ℕ) (r : Regs w 1021) (mem : Mem w), j + k = n → InP r → lxOf r = j → pcOf r = 0 →
      mdOf r = 0 → LeS (lpWG O fP MP base Sp C NP hNP q g G k j r mem)
        (lpWG O fP MP base Sp C NP hNP q g G' k j r mem) := by
  intro k
  induction k with
  | zero => intro j r mem hj h1 h2 h3 h4; exact hG r mem ⟨h1, by rw [h2]; omega, h3, h4⟩
  | succ k ih =>
    intro j r mem hjk hP hx hpc hm
    have hj : j < n := by omega
    simp only [lpWG]
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨rP, mP, hs⟩
    · exact leS_refl _
    · simp only [dkG]
      split_ifs
      · refine leS_map _ _ ?_ _
        obtain ⟨d1, d2, d3⟩ := dctl_props (q j) r hs (by rw [hpc]; simpa using hlen j hj)
        set r' := ext (dctl (q j) r hs) rP
        have e1 : InP r' := hInP _ _ (stab_ext _ _) (hInP _ _ d1 hP)
        have e4 : mdOf r' = 0 := by rw [md_ext]; exact d3 hm
        refine glK_mono _ _ (g j) j r' _ fun s m' => ?_
        exact ih (j + 1) _ m' (by omega) (inP_nxL InP hInP hInX r' j s e1)
          (lx_nxL r' (by omega) s) (pc_nxL r' j s) (by rw [md_nxL, e4])
      · exact leS_refl _
variable (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP base Sp C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
include hst hgl hw hC hI in
noncomputable def PhS.loop : PhS N O (fun r => InP r ∧ lxOf r = 0 ∧ pcOf r = 0 ∧ mdOf r = 0)
    (LoopEnd n InP) where
  W G r m := lpWG O fP MP base Sp C NP hNP q g G n 0 r m
  k := lfuel fP q 0 n 0
  mono G G' h r m hp := lpWG_mono O fP MP base Sp C NP hNP q g n InP hInP hInX hlen hn G G' h n 0 r m
    (by omega) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  dom F r m hp := by
    rw [← lpW_eq N O fP MP base Sp C NP hNP q g F, ← lfuel_add]
    exact loop_ge N O fP MP base Sp C NP hNP q g F n InP hInP hInX hst hgl hw hlen hn hC hI n 0 r m
      (by omega) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
end loop
section comb
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
noncomputable def ccWG (c : GCallS w 990) (sb : ℕ) (nxt2 : Regs w 1021 → Regs w 1021) (G : Cont w)
    (rL : Regs w 1021) (mem : Mem w) (f : ℕ) : PMF (Option (Regs w 1021 × Mem w × Trace)) :=
  (c.M.run O f (rd hC9 rL) (view c.base c.Sp mem)).bind fun
    | none => PMF.pure none
    | some (ri, mi, ti) =>
      if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt rL + ti.length ≤ c.C then
        (G (nxt2 (setLx (gpost c rL ri ti.length) 990))
          (svMem sb (gpost c rL ri ti.length) (merge c.base c.Sp mem mi) 990)).map
          (Machine.appendOut (ldTr sb 990 ++ (relT c.base ti ++ svTr sb 990)))
      else PMF.pure none
theorem ccW_eq (c : GCallS w 990) (sb F : ℕ) (nxt2 : Regs w 1021 → Regs w 1021) (rL : Regs w 1021)
    (mem : Mem w) (f : ℕ) : ccW N O c sb F nxt2 rL mem f = ccWG O c sb nxt2 (N.run O F) rL mem f :=
  rfl
variable (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
include hsel hdep hC hw hx hL hselL hret hS hQ in
noncomputable def PhS.ccall : PhS N O Pc Qc where
  W G r m := ccWG O c sb nxt2 G (nxt (setLx (ldW sb r m 990) 990)) m f
  k := 991 + (f + 1 + 991)
  mono G G' h r m hp := by
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨ri, mi, ti⟩
    · exact leS_refl _
    · simp only
      split_ifs
      · exact leS_map _ _ (h _ _ (hQ r m hp ri ti.length)) _
      · exact leS_refl _
  dom F r m hp := by
    have h := ccall_ge N sel hsel hdep O c hC hw sb F f nxt nxt2 r m (hL r m hp) (hselL r m hp) hret
      (hS r m hp)
    rw [setLx_self r (hx r hp), ccW_eq] at h
    rw [show 991 + (f + 1 + 991) + F = 991 + (f + 1 + (991 + F)) by omega]
    exact h
end comb
end Headline.Seg
end
section
set_option autoImplicit false
namespace Headline.Access
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg
variable {w : ℕ}
theorem disp_refl (r : Regs w 1021) : Disp r r := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem disp_setPc (r : Regs w 1021) (i : ℕ) : Disp (setPc r i) r :=
  disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem disp_setMd (r : Regs w 1021) (i : ℕ) : Disp (setMd r i) r :=
  disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem disp_saveG (r : Regs w 1021) : Disp (saveG r) r :=
  disp_trans (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_restoreG (r : Regs w 1021) : Disp (restoreG r) r :=
  disp_trans (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_setDS (r : Regs w 1021) (s : DS w) : Disp (setDS r s) r :=
  disp_hi _ _ fun i hi _ _ _ _ _ => setDS_out r s i (Or.inr (by omega))
theorem disp_fdan (r : Regs w 1021) (x y : Word w) :
    Disp (Function.update (Function.update r fdR x) anR y) r :=
  disp_trans (disp_upd (Function.update r fdR x) anR y (by decide) (by decide) (by decide) (by decide)
    (by decide)) (disp_upd r fdR x (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_ansL (r : Regs w 1021) : Disp (ansL r) r := by
  unfold ansL
  split_ifs
  · exact disp_refl r
  · exact disp_fdan r _ _
  · exact disp_fdan r _ _
  · exact disp_refl r
theorem disp_of_stab {r r' : Regs w 1021} (h : Stab r r') : Disp r r' :=
  disp_of r r' fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      exact h _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem ctr_set (r : Regs w 1021) {x : ℕ} (hx : x < 2 ^ w * 2 ^ w) : ctrOf (setCtr r x) = x := by
  unfold ctrOf setCtr
  rw [Function.update_self, Function.update_of_ne (by decide), Function.update_self]
  simp only [Word.ofNat]
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have : x / 2 ^ w < 2 ^ w := (Nat.div_lt_iff_lt_mul hp).mpr hx
  rw [Nat.mod_eq_of_lt this]
  exact Nat.div_add_mod' x (2 ^ w)
theorem dead_setCtr (r : Regs w 1021) (x : ℕ) : IsDead (setCtr r x) ↔ IsDead r := by
  simp only [IsDead, setCtr]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
section steps
variable (a : APar w) (r : Regs w 1021) (hd : ¬ IsDead r)
include hd
theorem step_0 (h : phOf r = 0) (h1 : (r 1).val ≠ 2 ^ w - 1) : (oramM a).step r = skipOp (entU r) := by
  rw [step_nd a r hd]; simp only [accStep]; rw [if_pos h, if_neg h1]
theorem step_1 (h : phOf r = 1) (hp : pcOf r < (a.pL (ctrOf r)).length ∨ mdOf r = 1) :
    (oramM a).step r = dopOp a.MP a.baseP a.SpP (a.CP (ctrOf r)) a.NP a.hNP (a.pL (ctrOf r)) r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_pos hp]
theorem step_1g (h : phOf r = 1) (hp : ¬ (pcOf r < (a.pL (ctrOf r)).length ∨ mdOf r = 1)) :
    (oramM a).step r = skipOp (lkU r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_neg hp]
theorem step_2 (h : phOf r = 2) : (oramM a).step r = svOp a.sbP spU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_3 (h : phOf r = 3) : (oramM a).step r = skipOp (lvU a r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_4 (h : phOf r = 4) : (oramM a).step r = ldOp (a.csb (lvOf r)) ldU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_5 (h : phOf r = 5) : (oramM a).step r = gcallOp hC9 (cLev a (ctrOf r) (lvOf r)) r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_6 (h : phOf r = 6) : (oramM a).step r = svOp (a.csb (lvOf r)) svU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_7 (h : phOf r = 7) : (oramM a).step r = ldOp a.sbP riU r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_8 (h : phOf r = 8) (hp : pcOf r < (a.pI (ctrOf r)).length ∨ mdOf r = 1) :
    (oramM a).step r = dopOp a.MP a.baseP a.SpP (a.CP (ctrOf r)) a.NP a.hNP (a.pI (ctrOf r)) r := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_pos hp]
theorem step_8g (h : phOf r = 8) (hp : ¬ (pcOf r < (a.pI (ctrOf r)).length ∨ mdOf r = 1)) :
    (oramM a).step r = skipOp (finU r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]; rw [if_neg hp]
theorem step_9 (h : phOf r = 9) : (oramM a).step r = skipOp (dueU a r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
theorem step_11 (h : phOf r = 11) : (oramM a).step r = skipOp (ansU r) := by
  rw [step_nd a r hd]; simp (config := {decide := true}) only [accStep, h, ite_true, ite_false]
end steps
theorem disp_u3 (r : Regs w 1021) (x y z : Word w) :
    Disp (Function.update (Function.update (Function.update r opR x) adR y) daR z) r :=
  disp_of _ _ fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true})
theorem disp_u5 (r : Regs w 1021) (x1 x2 x3 x4 x5 : Word w) :
    Disp (Function.update (Function.update (Function.update (Function.update (Function.update r rhR x1)
      rtR x2) rvR x3) fdR x4) anR x5) r :=
  disp_of _ _ fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true})
theorem disp_u01 (r : Regs w 1021) (x y : Word w) :
    Disp (Function.update (Function.update r 0 x) 1 y) r :=
  disp_of _ _ fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true})
def InD (k c : ℕ) (r : Regs w 1021) : Prop := phOf r = k ∧ Ok c r
def P2 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 2 ∧ lxOf r = 0 ∧ lvOf r = 0 ∧ Ok c r
def I3 (c j : ℕ) (r : Regs w 1021) : Prop := phOf r = 3 ∧ lxOf r = 0 ∧ lvOf r = j ∧ Ok c r
def P4 (c j : ℕ) (r : Regs w 1021) : Prop := phOf r = 4 ∧ lxOf r = 0 ∧ lvOf r = j ∧ Ok c r
def P7 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 7 ∧ lxOf r = 0 ∧ Ok c r
def P9 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 9 ∧ Ok c r
def P11 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 11 ∧ Ok c r
theorem inD_stab (k c : ℕ) (r r' : Regs w 1021) (h : Stab r r') (h' : InD k c r') : InD k c r :=
  ⟨(disp_of_stab h).ph.trans h'.1, ok_of_disp (disp_of_stab h) h'.2⟩
noncomputable def sel (a : APar w) (r : Regs w 1021) : Option (GCallS w 990) :=
  if phOf r = 5 ∧ ¬ IsDead r then some (cLev a (ctrOf r) (lvOf r)) else none
theorem sel_spec (a : APar w) (r : Regs w 1021) (cc : GCallS w 990) (h : sel a r = some cc) :
    (oramM a).step r = gcallOp hC9 cc r := by
  unfold sel at h
  split_ifs at h with hh
  cases h
  exact step_5 a r hh.2 hh.1
theorem sel_dep (a : APar w) (r r' : Regs w 1021) (h : HiEqG 990 r r') : sel a r = sel a r' := by
  have d := disp_of_hiEqG h
  simp only [sel, d.ph, d.ctr, d.lv, d.dead]
section seg
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
theorem one_le_w : 1 ≤ w := by
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h; norm_num at hw
  · exact h
include hw in
theorem entU_props (c : ℕ) (r : Regs w 1021) (hp : P0 c r) :
    InD 1 c (entU r) ∧ pcOf (entU r) = 0 ∧ mdOf (entU r) = 0 := by
  have hX := disp_trans (disp_setDS (Function.update (Function.update (Function.update r opR (r 0))
    adR (r 1)) daR (r 2)) { getDS r with key := (r 1).val }) (disp_u3 r (r 0) (r 1) (r 2))
  set X := setDS (Function.update (Function.update (Function.update r opR (r 0)) adR (r 1)) daR (r 2))
    { getDS r with key := (r 1).val }
  have hD := disp_trans (disp_setPc (setMd (setPh X 1) 0) 0) (disp_setMd (setPh X 1) 0)
  have e : entU r = setPc (setMd (setPh X 1) 0) 0 := rfl
  rw [e]
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ (ok_of_disp hX hp.2.2))⟩,
    pc_setPc _ (by omega), ?_⟩
  rw [md_setPc, md_setMd _ (by omega)]
noncomputable def sEnt (c : ℕ) : PhS (oramM a) O (P0 c) (fun r => InD 1 c r ∧ pcOf r = 0 ∧ mdOf r = 0) :=
  PhS.skip _ O _ _ entU (fun r hp => step_0 a r hp.2.2.1 hp.1 hp.2.1) (entU_props hw c)
noncomputable def sLk (fP c : ℕ) (hCP : a.CP c < 2 ^ w * 2 ^ w) (hlL : (a.pL c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s) :
    PhS (oramM a) O (fun r => InD 1 c r ∧ pcOf r = 0 ∧ mdOf r = 0)
      (fun r => InD 1 c r ∧ pcOf r = (a.pL c).length ∧ mdOf r = 0) :=
  PhS.dop (oramM a) O fP a.MP a.baseP a.SpP (a.CP c) a.NP a.hNP (a.pL c) (InD 1 c) (inD_stab 1 c)
    (fun r h hp => by
      have e := step_1 a r h.2.1 h.1 (by rw [h.2.2]; exact hp)
      rw [h.2.2] at e; exact e)
    (one_le_w hw) hlL hCP hIL
include hw in
theorem lkU_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : P2 c (lkU r) := by
  simp only [lkU]
  refine ⟨ph_set _ (by omega), by rw [lx_setPh, lx_setLx'], ?_, ?_⟩
  · rw [lv_setPh, (disp_setLx _ 0).lv, lv_set _ (by omega)]
  · exact ok_setPh _ _ (ok_of_disp (disp_setLx _ 0) (ok_setLv _ _ (ok_of_disp (disp_u5 r _ _ _ _ _) h)))
noncomputable def sLkG (c : ℕ) : PhS (oramM a) O
    (fun r => InD 1 c r ∧ pcOf r = (a.pL c).length ∧ mdOf r = 0) (P2 c) :=
  PhS.skip _ O _ _ lkU (fun r h => step_1g a r h.1.2.1 h.1.1 (by rw [h.1.2.2]; omega))
    (fun r h => lkU_props hw c r h.1.2)
include hw in
theorem spU_props (c : ℕ) (r : Regs w 1021) (h : P2 c r) : I3 c 0 (spU (setLx r 990)) := by
  have hD := disp_trans (disp_setLx (saveG (setLx r 990)) 0)
    (disp_trans (disp_saveG (setLx r 990)) (disp_setLx r 990))
  refine ⟨ph_set _ (by omega), by simp only [spU]; rw [lx_setPh, lx_setLx'], ?_, ?_⟩
  · simp only [spU]; rw [lv_setPh, hD.lv, h.2.2.1]
  · exact ok_setPh _ _ (ok_of_disp hD h.2.2.2)
include hw in
theorem sp_det (c : ℕ) (r : Regs w 1021) (m : Mem w) (hp : P2 c r) :
    DetExec (oramM a) O r m (spU (setLx r 990)) (svMem a.sbP r m 990) (svTr a.sbP 990) 991 := by
  have h := det_sv (oramM a) O a.sbP spU hw r m (fun i _ => step_2 a _
    (fun hd => hp.2.2.2.1 ((disp_setLx r i).dead.1 hd)) ((disp_setLx r i).ph.trans hp.1))
  have e := setLx_self r hp.2.1
  rw [e] at h
  exact h
noncomputable def sSp (c : ℕ) : PhS (oramM a) O (P2 c) (I3 c 0) :=
  PhS.det _ O _ _ 991 (fun r m => (spU (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))
    (fun r m hp => by dsimp only; exact sp_det a O hw c r m hp) (fun r _ hp => spU_props hw c r hp)
include hw in
theorem riU_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) :
    InD 8 c (riU r) ∧ pcOf (riU r) = 0 ∧ mdOf (riU r) = 0 := by
  set X := setDS (restoreG r) { getDS r with ne := neOf r }
  have hX := disp_trans (disp_setDS (restoreG r) { getDS r with ne := neOf r }) (disp_restoreG r)
  have hD := disp_trans (disp_setPc (setMd (setPh X 8) 0) 0) (disp_setMd (setPh X 8) 0)
  have e : riU r = setPc (setMd (setPh X 8) 0) 0 := rfl
  rw [e]
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ (ok_of_disp hX h))⟩,
    pc_setPc _ (by omega), ?_⟩
  rw [md_setPc, md_setMd _ (by omega)]
include hw in
theorem rl_det (c : ℕ) (r : Regs w 1021) (m : Mem w) (hp : P7 c r) :
    DetExec (oramM a) O r m (riU (setLx (ldW a.sbP r m 990) 990)) m (ldTr a.sbP 990) 991 := by
  have h := det_ld (oramM a) O a.sbP riU hw r m (fun i hi => by
    have hD := disp_trans (disp_setLx (ldW a.sbP r m i) i) (disp_ldW a.sbP r m hi)
    exact step_7 a _ (fun hd => hp.2.2.1 (hD.dead.1 hd)) (hD.ph.trans hp.1))
  have e := setLx_self r hp.2.1
  rw [e] at h
  exact h
noncomputable def sRl (c : ℕ) : PhS (oramM a) O (P7 c)
    (fun r => InD 8 c r ∧ pcOf r = 0 ∧ mdOf r = 0) :=
  PhS.det _ O _ _ 991 (fun r m => (riU (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))
    (fun r m hp => by dsimp only; exact rl_det a O hw c r m hp)
    (fun r m hp => riU_props hw c _ (ok_of_disp (disp_trans (disp_setLx _ 990)
      (disp_ldW a.sbP r m le_rfl)) hp.2.2))
noncomputable def sIn (fP c : ℕ) (hCP : a.CP c < 2 ^ w * 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    PhS (oramM a) O (fun r => InD 8 c r ∧ pcOf r = 0 ∧ mdOf r = 0)
      (fun r => InD 8 c r ∧ pcOf r = (a.pI c).length ∧ mdOf r = 0) :=
  PhS.dop (oramM a) O fP a.MP a.baseP a.SpP (a.CP c) a.NP a.hNP (a.pI c) (InD 8 c) (inD_stab 8 c)
    (fun r h hp => by
      have e := step_8 a r h.2.1 h.1 (by rw [h.2.2]; exact hp)
      rw [h.2.2] at e; exact e)
    (one_le_w hw) hlI hCP hII
include hw in
theorem finU_props (c : ℕ) (hc : c + 1 < 2 ^ w * 2 ^ w) (r : Regs w 1021) (h : Ok c r) :
    P9 (c + 1) (finU r) := by
  refine ⟨ph_set _ (by omega), fun hd => h.1 ((dead_setCtr r _).1 ((dead_setPh _ _).1 hd)), ?_⟩
  simp only [finU]; rw [ctr_setPh, ctr_set _ (by rw [h.2]; exact hc), h.2]
noncomputable def sFin (c : ℕ) (hc : c + 1 < 2 ^ w * 2 ^ w) : PhS (oramM a) O
    (fun r => InD 8 c r ∧ pcOf r = (a.pI c).length ∧ mdOf r = 0) (P9 (c + 1)) :=
  PhS.skip _ O _ _ finU (fun r h => step_8g a r h.1.2.1 h.1.1 (by rw [h.1.2.2]; omega))
    (fun r h => finU_props hw c hc r h.1.2)
end seg
section lev
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
theorem ldU_props (c : ℕ) (x : Regs w 1021) (h : Ok c x) :
    phOf (ldU x) = 5 ∧ lvOf (ldU x) = lvOf x ∧ Ok c (ldU x) := by
  have hG := disp_setG (setPh (setIn x (cmdOf x)) 5) 0
  have e : ldU x = setG (setPh (setIn x (cmdOf x)) 5) 0 := rfl
  rw [e]
  exact ⟨hG.ph.trans (ph_set _ (by omega)), hG.lv.trans ((lv_setPh _ _).trans (disp_setIn x _).lv),
    ok_of_disp hG (ok_setPh _ _ (ok_of_disp (disp_setIn _ _) h))⟩
include hw in
theorem post_props (c j : ℕ) (rL : Regs w 1021) (ri : Regs w 990) (k i : ℕ) (h : Ok c rL) :
    phOf (setLx (gpost (cLev a c j) rL ri k) i) = 6 ∧
      lvOf (setLx (gpost (cLev a c j) rL ri k) i) = lvOf rL ∧
      Ok c (setLx (gpost (cLev a c j) rL ri k) i) := by
  have e : setLx (gpost (cLev a c j) rL ri k) i =
      setLx (setLx (setPh (setG (ext rL ri) (gcnt rL + k)) 6) 0) i := rfl
  rw [e]
  have hD := disp_trans (disp_setLx (setLx (setPh (setG (ext rL ri) (gcnt rL + k)) 6) 0) i)
    (disp_setLx (setPh (setG (ext rL ri) (gcnt rL + k)) 6) 0)
  have hE := disp_trans (disp_setG (ext rL ri) (gcnt rL + k)) (disp_ext (le_refl 990) rL ri)
  exact ⟨hD.ph.trans (ph_set _ (by omega)), hD.lv.trans ((lv_setPh _ _).trans hE.lv),
    ok_of_disp hD (ok_setPh _ _ (ok_of_disp hE h))⟩
theorem call_hL (c j : ℕ) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r) (i : ℕ) (hi : i ≤ 990) :
    (oramM a).step (setLx (ldW (a.csb j) r mem i) i) =
      ldOp (a.csb j) ldU (setLx (ldW (a.csb j) r mem i) i) := by
  have hD := disp_trans (disp_setLx (ldW (a.csb j) r mem i) i) (disp_ldW (a.csb j) r mem hi)
  rw [step_4 a _ (fun hd => h.2.2.2.1 (hD.dead.1 hd)) (hD.ph.trans h.1), hD.lv, h.2.2.1]
include hw in
theorem call_sel (c j : ℕ) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r) :
    sel a (ldU (setLx (ldW (a.csb j) r mem 990) 990)) = some (cLev a c j) := by
  have hD : Disp (setLx (ldW (a.csb j) r mem 990) 990) r :=
    disp_trans (disp_setLx _ 990) (disp_ldW _ r mem le_rfl)
  obtain ⟨h5, hlv, hok⟩ := ldU_props hw c _ (ok_of_disp hD h.2.2.2)
  simp only [sel]; rw [if_pos ⟨h5, hok.1⟩, hok.2, hlv, hD.lv, h.2.2.1]
include hw in
theorem call_hS (c j : ℕ) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r) (ri : Regs w 990)
    (k i : ℕ) (_hi : i ≤ 990) :
    (oramM a).step (setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) i) =
      svOp (a.csb j) svU
        (setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) i) := by
  have hD : Disp (setLx (ldW (a.csb j) r mem 990) 990) r :=
    disp_trans (disp_setLx _ 990) (disp_ldW _ r mem le_rfl)
  obtain ⟨_, hlv, hok⟩ := ldU_props hw c _ (ok_of_disp hD h.2.2.2)
  obtain ⟨h6, hlv', hok'⟩ := post_props a hw c j _ ri k i hok
  rw [step_6 a _ hok'.1 h6, hlv', hlv, hD.lv, h.2.2.1]
include hw in
theorem call_hQ (c j : ℕ) (hj : j + 1 < 2 ^ w) (r : Regs w 1021) (mem : Mem w) (h : P4 c j r)
    (ri : Regs w 990) (k : ℕ) :
    I3 c (j + 1)
      (svU (setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) 990)) := by
  have hD : Disp (setLx (ldW (a.csb j) r mem 990) 990) r :=
    disp_trans (disp_setLx _ 990) (disp_ldW _ r mem le_rfl)
  obtain ⟨_, hlv, hok⟩ := ldU_props hw c _ (ok_of_disp hD h.2.2.2)
  obtain ⟨_, hlv', hok'⟩ := post_props a hw c j _ ri k 990 hok
  set s := setLx (gpost (cLev a c j) (ldU (setLx (ldW (a.csb j) r mem 990) 990)) ri k) 990
  have hs : lvOf s = j := by rw [hlv', hlv, hD.lv, h.2.2.1]
  simp only [svU]
  refine ⟨ph_set _ (by omega), by rw [lx_setPh, lx_setLx'], ?_, ?_⟩
  · rw [lv_setPh, (disp_setLx _ 0).lv, hs, lv_set _ hj]
  · exact ok_setPh _ _ (ok_of_disp (disp_setLx _ 0) (ok_setLv _ _ (ok_of_disp (disp_ansL s) hok')))
noncomputable def sCall (fC : ℕ → ℕ) (c j : ℕ) (hC : a.cC j < 2 ^ w * 2 ^ w) (hj : j + 1 < 2 ^ w) :
    PhS (oramM a) O (P4 c j) (I3 c (j + 1)) :=
  PhS.ccall (oramM a) (sel a) (sel_spec a) (sel_dep a) O (P4 c j) (I3 c (j + 1)) (cLev a c j) hC hw
    (a.csb j) (fC j) ldU svU (fun _ h => h.2.1) (call_hL a c j) (call_sel a hw c j)
    (fun r => by simp only [cLev, setLx, Function.update_self]) (call_hS a hw c j)
    (call_hQ a hw c j hj)
noncomputable def sGo (c j : ℕ) (hj : j < a.L) (hf : a.full c j = true) :
    PhS (oramM a) O (I3 c j) (P4 c j) :=
  PhS.skip _ O _ _ (lvU a) (fun r h => step_3 a r h.2.2.2.1 h.1) (fun r h => by
    have e : lvU a r = setPh r 4 := by
      simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_pos hf]
    rw [e]
    exact ⟨ph_set _ (by omega), by rw [lx_setPh, h.2.1], by rw [lv_setPh, h.2.2.1],
      ok_setPh _ _ h.2.2.2⟩)
noncomputable def sEmp (c j : ℕ) (hj : j < a.L) (hf : a.full c j = false) (hj' : j + 1 < 2 ^ w) :
    PhS (oramM a) O (I3 c j) (I3 c (j + 1)) :=
  PhS.skip _ O _ _ (lvU a) (fun r h => step_3 a r h.2.2.2.1 h.1) (fun r h => by
    have e : lvU a r = setLv r (j + 1) := by
      simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_neg (by simp [hf])]
    rw [e]
    exact ⟨by rw [ph_setLv, h.1], by rw [lx_setLv, h.2.1], lv_set _ hj', ok_setLv _ _ h.2.2.2⟩)
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
noncomputable def sLev (c j : ℕ) : PhS (oramM a) O (I3 c j) (I3 c (j + 1)) :=
  if hj : j < a.L then
    (if hf : a.full c j = true then (sGo a O hw c j hj hf).comp
      (sCall a O hw fC c j (hcC j hj) (by omega))
    else sEmp a O c j hj (by simpa using hf) (by omega))
  else PhS.bot _ O _ _
noncomputable def sEnd (c : ℕ) : PhS (oramM a) O (I3 c a.L) (P7 c) :=
  PhS.skip _ O _ _ (lvU a) (fun r h => step_3 a r h.2.2.2.1 h.1) (fun r h => by
    have e : lvU a r = setLx (setPh r 7) 0 := by
      simp only [lvU]; rw [if_neg (by rw [h.2.2.1]; omega)]
    rw [e]
    exact ⟨(disp_setLx _ 0).ph.trans (ph_set _ (by omega)), lx_setLx' _,
      ok_of_disp (disp_setLx _ 0) (ok_setPh _ _ h.2.2.2)⟩)
noncomputable def sLoop (c : ℕ) : PhS (oramM a) O (I3 c 0) (P7 c) :=
  (PhS.chain (I3 c) (sLev a O hw fC hLw hcC c) a.L).comp (sEnd a O hw c)
end lev
section acc
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ)
  (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
noncomputable def accS : PhS (oramM a) O (P0 c) (P9 (c + 1)) :=
  (sEnt a O hw c).comp ((sLk a O hw fP c hCP hlL hIL).comp ((sLkG a O hw c).comp
    ((sSp a O hw c).comp ((sLoop a O hw fC hLw hcC c).comp ((sRl a O hw c).comp
      ((sIn a O hw fP c hCP hlI hII).comp (sFin a O hw c hc)))))))
end acc
section fin
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w)
noncomputable def sNo (c : ℕ) (hdue : a.due c = false) : PhS (oramM a) O (P9 c) (P11 c) :=
  PhS.skip _ O _ _ (dueU a) (fun r h => step_9 a r h.2.1 h.1) (fun r h => by
    have e : dueU a r = setPh r 11 := by simp only [dueU]; rw [h.2.2, hdue]; rfl
    rw [e]; exact ⟨ph_set _ (by omega), ok_setPh _ _ h.2⟩)
noncomputable def sReb (c : ℕ) (hdue : a.due c = true) :
    PhS (oramM a) O (P9 c) (fun r => phOf r = 10 ∧ Ok c r) :=
  PhS.skip _ O _ _ (dueU a) (fun r h => step_9 a r h.2.1 h.1) (fun r h => by
    have e : dueU a r = setPh r 10 := by simp only [dueU]; rw [h.2.2, hdue]; rfl
    rw [e]; exact ⟨ph_set _ (by omega), ok_setPh _ _ h.2⟩)
include hw in
theorem ansU_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : Halted c (ansU r) := by
  have hD := disp_u01 r (r anR) (Word.ofNat w (2 ^ w - 1))
  refine ⟨ph_set _ (by omega), ?_, ok_setPh _ _ (ok_of_disp hD h)⟩
  have e : ansU r 1 = Word.ofNat w (2 ^ w - 1) := by
    simp only [ansU, setPh]
    rw [Function.update_of_ne (by decide), Function.update_self]
  rw [e]; exact ofNat_val (by have := Nat.two_pow_pos w; omega)
noncomputable def sAns (c : ℕ) : PhS (oramM a) O (P11 c) (Halted c) :=
  PhS.skip _ O _ _ ansU (fun r h => step_11 a r h.2.1 h.1) (fun r h => ansU_props hw c r h.2)
end fin
section whole
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ)
  (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
  (hdue : a.due (c + 1) = false)
noncomputable def accF : PhS (oramM a) O (P0 c) (Halted (c + 1)) :=
  (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII).comp
    ((sNo a O hw (c + 1) hdue).comp (sAns a O hw (c + 1)))
end whole
end Headline.Access
end
section
set_option autoImplicit false
namespace Headline.Frame
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access
variable {w : ℕ}
section mid
theorem lkU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 993) : lkU r i = r i := by
  have hne : ∀ j : Fin (1021 + 3), 993 ≤ j.val → i ≠ j := fun j hj e => by subst e; omega
  have e1 := hne phR (by decide)
  have e2 := hne lxR (by decide)
  have e3 := hne lvR (by decide)
  have e4 := hne rhR (by decide)
  have e5 := hne rtR (by decide)
  have e6 := hne rvR (by decide)
  have e7 := hne fdR (by decide)
  have e8 := hne anR (by decide)
  simp only [lkU, setPh, setLx, setLv, Function.update_apply, e1, e2, e3, e4, e5, e6, e7, e8, if_false]
theorem riU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : riU r i = r i := by
  have hne : ∀ j : Fin (1021 + 3), 963 ≤ j.val → i ≠ j := fun j hj e => by subst e; omega
  have e1 := hne phR (by decide)
  have e2 := hne pcR (by decide)
  have e3 := hne mdR (by decide)
  have e4 := hne gLo (by decide)
  have e5 := hne gHi (by decide)
  simp only [riU, setPh, setPc, setMd, Function.update_apply, e1, e2, e3, if_false]
  rw [setDS_out _ _ i (Or.inl hi)]
  simp only [restoreG, Function.update_apply, e4, e5, if_false]
end mid
end Headline.Frame
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section ccall
open Headline.CCall
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
variable (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r')
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
  (hlay : ∀ x, ((sb ≤ x ∧ x < sb + 990) ∨ (c.base ≤ x ∧ x < c.base + c.Sp)) →
    (x < bP ∨ bP + SpP ≤ x) ∧ (x < sbP ∨ sbP + 960 ≤ x))
  (hnxt : ∀ x x' : Regs w 1021, (∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) → nxt x = nxt x')
include hlay in
theorem mem_after_spl {rP : Regs w 960} {m mh mP : Mem w} (hm : m = ovl sbP rP (merge bP SpP mh mP))
    (X : Regs w 1021) (mi : Mem w) :
    svMem sb X (merge c.base c.Sp m mi) 990 =
      ovl sbP rP (merge bP SpP (svMem sb X (merge c.base c.Sp mh mi) 990) mP) := by
  funext x
  by_cases hs : sb ≤ x ∧ x < sb + 990
  · have := hlay x (Or.inl hs)
    simp only [svMem, ovl, merge]
    rw [if_pos hs, dif_neg (by omega), if_neg (by omega), if_pos hs]
  by_cases hc : c.base ≤ x ∧ x < c.base + c.Sp
  · have := hlay x (Or.inr hc)
    simp only [svMem, ovl, merge]
    rw [if_neg hs, if_pos hc, dif_neg (by omega), if_neg (by omega), if_neg hs, if_pos hc]
  · have e : svMem sb X (merge c.base c.Sp m mi) 990 x = m x := by
      simp only [svMem, merge]; rw [if_neg hs, if_neg hc]
    have e' : svMem sb X (merge c.base c.Sp mh mi) 990 x = mh x := by
      simp only [svMem, merge]; rw [if_neg hs, if_neg hc]
    rw [e, hm]
    simp only [ovl]
    split_ifs with h1
    · rfl
    · simp only [merge]; split_ifs with h2
      · rfl
      · exact e'.symm
end ccall
end Headline.PForm
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section sat
open Headline.Access
theorem inD_hi (k c : ℕ) (n : ℕ) (r r' : Regs w 1021) (h : HiEq r r')
    (hq : InD k c r ∧ pcOf r = n ∧ mdOf r = 0) : InD k c r' ∧ pcOf r' = n ∧ mdOf r' = 0 := by
  have d := disp_hiEq h
  refine ⟨⟨d.ph.symm.trans hq.1.1, fun hd => hq.1.2.1 (d.dead.2 hd), d.ctr.symm.trans hq.1.2.2⟩, ?_, ?_⟩
  · unfold pcOf; rw [← h pcR (by decide)]; exact hq.2.1
  · unfold mdOf; rw [← h mdR (by decide)]; exact hq.2.2
theorem ldU_hi (x x' : Regs w 1021) (h : ∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) :
    ldU x = ldU x' := by
  have e1 : cmdOf x = cmdOf x' := by
    simp only [cmdOf, flagK, lvOf, h fdR (by decide), h rhR (by decide), h rtR (by decide),
      h lvR (by decide), h adR (by decide)]
    congr
  simp only [ldU]
  rw [e1, setIn_R0 (K := 1021) h]
end sat
section spill
open Headline.CCall
theorem jr_spill (bP SpP sbP : ℕ) (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP) (e : ℕ)
    (u : Regs w 1021 → Regs w 1021) (hu : ∀ r r', HiEq r r' → HiEq (u r) (u r'))
    {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP (.win e) rh mh rP mP r m) :
    JR bP SpP sbP .spl (u (setLx rh 990)) (svMem sbP rh mh 990) rP mP (u (setLx r 990))
      (svMem sbP r m 990) := by
  refine ⟨hu _ _ fun i hi => ?_, funext fun x => ?_⟩
  · simp only [setLx, Function.update_apply]
    split_ifs
    · rfl
    · exact hJ.1 i hi
  · by_cases h1 : sbP ≤ x ∧ x < sbP + 960
    · simp only [svMem, ovl]
      rw [if_pos ⟨h1.1, by omega⟩, dif_pos h1]
      have hv : (wI (x - sbP)).val = x - sbP + 3 := by rw [wI_val (by omega)]; omega
      rw [hJ.2.2.1 (wI (x - sbP)) (by rw [hv]; omega)]
      congr 1; exact Fin.ext hv
    by_cases h2 : sbP ≤ x ∧ x < sbP + 990
    · simp only [svMem, ovl, merge]
      rw [if_pos h2, dif_neg h1, if_neg (by omega), if_pos h2]
      exact hJ.1 _ (by rw [wI_val (by omega)]; omega)
    · simp only [svMem, ovl]
      rw [if_neg h2, dif_neg h1, hJ.2.2.2 x (by omega)]
      simp only [merge, svMem]
      split_ifs <;> first | rfl | omega
theorem jr_reload (bP SpP sbP : ℕ) (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
    (u : Regs w 1021 → Regs w 1021) (hu : ∀ r r', HiEq r r' → HiEq (u r) (u r'))
    (hlo : ∀ r (i : Fin (1021 + 3)), i.val < 963 → u r i = r i)
    {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP .spl rh mh rP mP r m) :
    JR bP SpP sbP (.win 0) (u (setLx (ldW sbP rh mh 990) 990)) mh rP mP
      (u (setLx (ldW sbP r m 990) 990)) m := by
  have hm := hJ.2
  refine ⟨hu _ _ fun i hi => ?_, fun i hi _ => absurd hi (Nat.not_lt_zero _), fun i h => ?_,
    fun x hx => ?_⟩
  · simp only [setLx, Function.update_apply]
    split_ifs
    · rfl
    · simp only [ldW]
      split_ifs with h3
      · rw [hm]; simp only [ovl, merge]
        rw [dif_neg (by omega), if_neg (by omega)]
      · exact hJ.1 i hi
  · rw [hlo _ i h.2]
    simp only [setLx, Function.update_apply]
    rw [if_neg (fun e => by subst e; revert h; decide)]
    simp only [ldW]; rw [if_pos ⟨h.1, by omega⟩, hm]
    simp only [ovl]; rw [dif_pos ⟨by omega, by omega⟩]
    congr 1; apply Fin.ext; simp only; omega
  · rw [hm]; simp only [ovl]; rw [dif_neg (by omega)]
end spill
section mid
open Headline.Access Headline.CCall
theorem lvU_hu (a : APar w) (r r' : Regs w 1021) (h : HiEq r r') : HiEq (lvU a r) (lvU a r') := by
  have d := disp_hiEq h
  intro i hi
  simp only [lvU, d.lv, d.ctr]
  split_ifs <;> simp only [CCall.setPh, setLv, setLx, Function.update_apply] <;>
    split_ifs <;> first | rfl | exact h i hi
theorem lvU_lo (a : APar w) (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : lvU a r i = r i := by
  simp only [lvU]
  split_ifs <;> simp only [CCall.setPh, setLv, setLx] <;>
    simp only [Function.update_of_ne (ne_hi i phR hi (by decide)), Function.update_of_ne (ne_hi i lvR hi (by decide)),
      Function.update_of_ne (ne_hi i lxR hi (by decide))]
theorem lkU_hu (r r' : Regs w 1021) (h : HiEq r r') : HiEq (lkU r) (lkU r') := by
  intro i hi
  simp only [lkU, CCall.setPh, setLx, setLv, Function.update_apply, getDS_hi h]
  split_ifs <;> first | rfl | exact h i hi
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem qi_I3 (md : Md) (j : ℕ) : QI a.baseP a.SpP a.sbP md (I3 (w := w) c j) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e5 c hq.2.2.2⟩
theorem qi_P4 (md : Md) (j : ℕ) : QI a.baseP a.SpP a.sbP md (P4 (w := w) c j) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e5 c hq.2.2.2⟩
theorem qi_P7 (md : Md) : QI a.baseP a.SpP a.sbP md (P7 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, -, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e5 c hq.2.2⟩
theorem qi_P2 (md : Md) : QI a.baseP a.SpP a.sbP md (P2 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e5 c hq.2.2.2⟩
theorem entU_hu (r r' : Regs w 1021) (h : HiEq r r') (hl : ∀ i : Fin (1021 + 3), i.val < 3 → r i = r' i) :
    HiEq (entU r) (entU r') := by
  have e0 := hl 0 (by decide)
  have e1 := hl 1 (by decide)
  have e2 := hl 2 (by decide)
  intro i hi
  simp only [entU, setPc, setMd, setPh, Function.update_apply, e0, e1, e2, getDS_hi h]
  split_ifs
  · rfl
  · rfl
  · rfl
  · simp only [setDS, Function.update_apply]
    split_ifs <;> first | rfl | exact h i hi
theorem entU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : entU r i = r i := by
  simp only [entU, setPc, setMd, setPh]
  rw [Function.update_of_ne (ne_hi i pcR hi (by decide)), Function.update_of_ne (ne_hi i mdR hi (by decide)),
    Function.update_of_ne (ne_hi i phR hi (by decide)), setDS_out _ _ i (Or.inl hi),
    Function.update_of_ne (ne_hi i daR hi (by decide)), Function.update_of_ne (ne_hi i adR hi (by decide)),
    Function.update_of_ne (ne_hi i opR hi (by decide))]
theorem finU_hu (r r' : Regs w 1021) (h : HiEq r r') : HiEq (finU r) (finU r') := by
  have d := disp_hiEq h
  intro i hi
  simp only [finU, setPh, setCtr, Function.update_apply, d.ctr]
  split_ifs <;> first | rfl | exact h i hi
theorem finU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : finU r i = r i := by
  simp only [finU, setPh, setCtr]
  rw [Function.update_of_ne (ne_hi i phR hi (by decide)), Function.update_of_ne (ne_hi i ctHi hi (by decide)),
    Function.update_of_ne (ne_hi i ctLo hi (by decide))]
theorem qi_D (md : Md) (k c n : ℕ) :
    QI a.baseP a.SpP a.sbP md (fun r : Regs w 1021 => InD k c r ∧ pcOf r = n ∧ mdOf r = 0) :=
  qi_hi _ _ _ _ _ fun r r' h hq => inD_hi k c n r r' h hq
theorem qi_P9 (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (P9 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e5 c hq.2⟩
end mid
end Headline.PForm
end
section
set_option autoImplicit false
namespace Headline.RSeg
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.CCall Headline.BCall Headline.Seg
variable {w : ℕ}
section inst
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (P Q : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (hw : 990 < 2 ^ w)
  (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021) (hx : ∀ r, P r → lxOf r = 0)
include hsel hdep hC hw hx in
noncomputable def PhS.bcall
    (hZ : ∀ r, P r → ∀ i ≤ 990, N.step (setLx (zW r i) i) = zOp nxt (setLx (zW r i) i))
    (hselL : ∀ r, P r → sel (nxt (setLx (zW r 990) 990)) = some c)
    (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
    (hS : ∀ r, P r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
      N.step (setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) i) =
        svOp sb nxt2 (setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) i))
    (hQ : ∀ r, P r → ∀ (ri : Regs w 990) (k : ℕ),
      Q (nxt2 (setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) 990))) : PhS N O P Q :=
  PhS.pcall N sel hsel hdep O P Q c hC 991 991 f (fun r m => (nxt (setLx (zW r 990) 990), m, []))
    (fun r m hp => by
      dsimp only
      have h := det_z N O nxt hw r m (hZ r hp)
      rw [setLx_self r (hx r hp)] at h
      exact h)
    (fun r _ hp => hselL r hp) (fun r m => (nxt2 (setLx r 990), svMem sb r m 990, svTr sb 990))
    (fun r m hp ri k m' => by
      dsimp only
      have h0 : setLx (gpost c (nxt (setLx (zW r 990) 990)) ri k) 0 =
          gpost c (nxt (setLx (zW r 990) 990)) ri k := by
        simp only [setLx, gpost]; rw [← hret]; exact Function.update_eq_self _ _
      have hd := det_sv N O sb nxt2 hw (gpost c (nxt (setLx (zW r 990) 990)) ri k) m' (hS r hp ri k)
      rw [h0] at hd
      exact hd)
    (fun r _ hp ri k _ => hQ r hp ri k)
end inst
end Headline.RSeg
end
section
set_option autoImplicit false
namespace Headline.Rebuild
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access Headline.BCall Headline.RSeg
variable {w : ℕ}
section steps
variable (a : APar w) (p : RPar w) (r : Regs w 1021) (hd : ¬ IsDead r)
include hd
theorem step_10 (h : phOf r = 10) : (oramM (withR a p)).step r = skipOp (r10U r) := by
  rw [step_rb a p r hd (Or.inl h)]; simp (config := {decide := true}) only [rbStep, h, ite_true]
theorem step_12d (h : phOf r = 12) (hx : lxOf r < p.nX)
    (hp : pcOf r < (qX (w := w) p.xa0 (lxOf r)).length ∨ mdOf r = 1) :
    (oramM (withR a p)).step r =
      dopOp a.MP a.baseP a.SpP (p.CX (ctrOf r)) a.NP a.hNP (qX p.xa0 (lxOf r)) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_pos hp]
theorem step_12g (h : phOf r = 12) (hx : lxOf r < p.nX)
    (hp : ¬ (pcOf r < (qX (w := w) p.xa0 (lxOf r)).length ∨ mdOf r = 1)) :
    (oramM (withR a p)).step r = glOp (gX p.xout (lxOf r)) (lxOf r) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_neg hp]
theorem step_12e (h : phOf r = 12) (hx : ¬ lxOf r < p.nX) :
    (oramM (withR a p)).step r = skipOp (setLx (setPh r 13) 0) := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_neg hx]
theorem step_13 (h : phOf r = 13) : (oramM (withR a p)).step r = svOp a.sbP spR r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_14 (h : phOf r = 14) : (oramM (withR a p)).step r = zC 14 r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_15 (h : phOf r = 15) : (oramM (withR a p)).step r =
    cOp (p.cA (ctrOf r)) (fun r => setLv (setLx (setPh r 16) 0) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_19 (h : phOf r = 19) : (oramM (withR a p)).step r = zC 19 r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_20 (h : phOf r = 20) : (oramM (withR a p)).step r =
    cOp (p.cB (ctrOf r)) (fun r => setLx (setPh r 21) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_21 (h : phOf r = 21) : (oramM (withR a p)).step r = zOp bnx r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_23 (h : phOf r = 23) : (oramM (withR a p)).step r =
    svOp (a.csb (p.tj (ctrOf r))) (fun r => setLx (setPh r 24) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_24 (h : phOf r = 24) : (oramM (withR a p)).step r = zC 24 r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_25 (h : phOf r = 25) : (oramM (withR a p)).step r =
    cOp (p.cC (ctrOf r)) (fun r => setLx (setPh r 26) 0) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_26 (h : phOf r = 26) : (oramM (withR a p)).step r = ldOp a.sbP bI r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_27d (h : phOf r = 27) (hx : lxOf r < p.nB (ctrOf r) + 1)
    (hp : pcOf r < (qB (w := w) p.bB (lxOf r)).length ∨ mdOf r = 1) :
    (oramM (withR a p)).step r =
      dopOp a.MP a.baseP a.SpP (p.CB (ctrOf r)) a.NP a.hNP (qB p.bB (lxOf r)) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_pos hp]
theorem step_27g (h : phOf r = 27) (hx : lxOf r < p.nB (ctrOf r) + 1)
    (hp : ¬ (pcOf r < (qB (w := w) p.bB (lxOf r)).length ∨ mdOf r = 1)) :
    (oramM (withR a p)).step r = glOp (gB p.src (lxOf r)) (lxOf r) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_pos hx, if_neg hp]
theorem step_27e (h : phOf r = 27) (hx : ¬ lxOf r < p.nB (ctrOf r) + 1) :
    (oramM (withR a p)).step r = skipOp (setPh r 11) := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]; rw [if_neg hx]
end steps
theorem lx_setMd (r : Regs w 1021) (k : ℕ) : lxOf (setMd r k) = lxOf r := by
  simp only [lxOf, setMd]; rw [Function.update_of_ne (by decide)]
theorem lx_setPc (r : Regs w 1021) (k : ℕ) : lxOf (setPc r k) = lxOf r := by
  simp only [lxOf, setPc]; rw [Function.update_of_ne (by decide)]
theorem disp_zW (r : Regs w 1021) {k : ℕ} (hk : k ≤ 990) : Disp (zW r k) r := disp_ldW 0 r _ hk
theorem disp_kept (r r' : Regs w 1021) (h : ∀ i, PerfORAM.EmbedR.KeptR i → r i = r' i) : Disp r r' :=
  disp_of r r' fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact h _ (CPhase.kept_cR 2 (by norm_num))
    · exact h _ (CPhase.kept_cR 4 (by norm_num))
    · exact h _ (CPhase.kept_cR 5 (by norm_num))
    · exact h _ (CPhase.kept_cR 6 (by norm_num))
    · exact h _ (CPhase.kept_cR 26 (by norm_num))
theorem disp_cpre (r : Regs w 1021) : Disp (CPhase.cpre r) r :=
  disp_kept _ _ fun i hi => CPhase.cpre_kept r i hi
theorem disp_setIdx (r : Regs w 1021) (n : ℕ) : Disp (PerfORAM.EmbedR.setIdx r n) r :=
  disp_kept _ _ fun _ hi => PerfORAM.EmbedR.setIdx_kept _ _ _ hi.2.1 hi.2.2
def R10 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 10 ∧ Ok c r
def InL (k c : ℕ) (r : Regs w 1021) : Prop := phOf r = k ∧ Ok c r
def L0 (k c : ℕ) (r : Regs w 1021) : Prop := InL k c r ∧ lxOf r = 0 ∧ pcOf r = 0 ∧ mdOf r = 0
def CE (k : ℕ) (cc : PerfORAM.EmbedR.Circ w) (c : ℕ) (r : Regs w 1021) : Prop :=
  phOf r = k ∧ Ok c r ∧ (PerfORAM.EmbedR.gateAt cc (PerfORAM.EmbedR.idx r)).isSome = false
theorem inL_stab (k c : ℕ) (r r' : Regs w 1021) (h : Stab r r') (h' : InL k c r') : InL k c r :=
  ⟨(disp_of_stab h).ph.trans h'.1, ok_of_disp (disp_of_stab h) h'.2⟩
theorem inL_setLx (k c : ℕ) (r : Regs w 1021) (i : ℕ) (h : InL k c r) : InL k c (setLx r i) :=
  ⟨(disp_setLx r i).ph.trans h.1, ok_of_disp (disp_setLx r i) h.2⟩
section gen
variable (N : Machine w 1021) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
noncomputable def sCirc (k : ℕ) (hk : k + 1 < 2 ^ w) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (hz : ∀ r, ¬ IsDead r → phOf r = k → N.step r = zC k r)
    (hcs : ∀ r, ¬ IsDead r → phOf r = k + 1 →
      (PerfORAM.EmbedR.gateAt (cf (ctrOf r)) (PerfORAM.EmbedR.idx r)).isSome = true →
      N.step r = PerfORAM.EmbedR.embedStep (cf (ctrOf r)) r)
    (hcc : COk (cf c)) : PhS N O (Z k c) (CE (k + 1) (cf c) c) :=
  PhS.circ N O (Z k c) (CE (k + 1) (cf c) c) (cf c) (InL (k + 1) c)
    (fun r r' hk' h => ⟨(disp_kept r' r hk').ph.trans h.1, ok_of_disp (disp_kept r' r hk') h.2⟩)
    (fun r h hg => by
      have e := hcs r h.2.1 h.1 (by rw [h.2.2]; exact Option.isSome_iff_ne_none.mpr hg)
      rw [h.2.2] at e; exact e)
    hcc.1 hcc.2.1 hcc.2.2.1 hcc.2.2.2 991
    (fun r _ => (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1), []))
    (fun r m hp => by
      have h := det_z N O (fun r => setPh (CPhase.cpre r) (k + 1)) hw r m (fun i hi => by
        have hD := disp_trans (disp_setLx (zW r i) i) (disp_zW r hi)
        exact hz _ (fun hd => hp.2.2.1 (hD.dead.1 hd)) (hD.ph.trans hp.1))
      rw [setLx_self r hp.2.1] at h
      exact h)
    (fun r m hp => by
      have hD := disp_trans (disp_cpre _) (disp_trans (disp_setLx (zW r 990) 990) (disp_zW r le_rfl))
      refine ⟨⟨ph_set _ hk, ok_setPh _ _ (ok_of_disp hD hp.2.2)⟩, fun i hi => ?_, ?_⟩
      · simp only [setPh]
        rw [Function.update_of_ne (fun e => (CPhase.kept_cR 2 (by norm_num)).1 (e ▸ hi))]
        exact CPhase.clean_cpre_zW r 990 i hi
      · have e1 : setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1) PerfORAM.EmbedR.iG =
            CPhase.cpre (setLx (zW r 990) 990) PerfORAM.EmbedR.iG := by
          simp only [setPh]; rw [Function.update_of_ne (by decide)]
        have e2 : setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1) PerfORAM.EmbedR.iGh =
            CPhase.cpre (setLx (zW r 990) 990) PerfORAM.EmbedR.iGh := by
          simp only [setPh]; rw [Function.update_of_ne (by decide)]
        simp only [PerfORAM.EmbedR.idx]; rw [e1, e2]; exact CPhase.idx_cpre _)
    (fun r m hp => by
      dsimp only
      have hD' := disp_setIdx (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1)) (cf c).length
      refine ⟨hD'.ph.trans (ph_set _ hk), ?_, ?_⟩
      · exact ok_of_disp hD' (ok_setPh _ _ (ok_of_disp (disp_trans (disp_cpre _)
          (disp_trans (disp_setLx (zW r 990) 990) (disp_zW r le_rfl))) hp.2.2))
      · rw [PerfORAM.EmbedR.idx_setIdx _ _ hcc.1]
        simp [PerfORAM.EmbedR.gateAt])
noncomputable def sCEnd (k : ℕ) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (nx : Regs w 1021 → Regs w 1021) (Q : Regs w 1021 → Prop)
    (hs : ∀ r, ¬ IsDead r → phOf r = k → N.step r = cOp (cf (ctrOf r)) nx r)
    (hQ : ∀ r, phOf r = k → Ok c r → Q (nx r)) : PhS N O (CE k (cf c) c) Q :=
  PhS.skip N O _ Q nx (fun r h => by
    rw [hs r h.2.1.1 h.1, h.2.1.2]; simp only [cOp]; rw [if_neg (by rw [h.2.2]; simp)])
    (fun r h => hQ r h.1 h.2.1)
end gen
section seg
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w)
include hw in
theorem r10U_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : L0 12 c (r10U r) := by
  have hD := disp_trans (disp_setMd (setPc (setLx (setPh r 12) 0) 0) 0)
    (disp_trans (disp_setPc (setLx (setPh r 12) 0) 0) (disp_setLx (setPh r 12) 0))
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ h)⟩, ?_, ?_, ?_⟩
  · simp only [r10U]; rw [lx_setMd, lx_setPc, lx_setLx']
  · simp only [r10U]; rw [pc_setMd, pc_setPc _ (by omega)]
  · simp only [r10U]; rw [md_setMd _ (by omega)]
noncomputable def sEntR (c : ℕ) : PhS (oramM (withR a p)) O (R10 c) (L0 12 c) :=
  PhS.skip _ O _ _ r10U (fun r h => step_10 a p r h.2.1 h.1) (fun r h => r10U_props hw c r h.2)
noncomputable def sXl (fP c : ℕ) (hnX : p.nX < 2 ^ w) (hCX : p.CX c < 2 ^ w * 2 ^ w) :
    PhS (oramM (withR a p)) O (L0 12 c) (LoopEnd p.nX (InL 12 c)) :=
  PhS.loop (oramM (withR a p)) O fP a.MP a.baseP a.SpP (p.CX c) a.NP a.hNP (qX p.xa0) (gX p.xout)
    p.nX (InL 12 c) (inL_stab 12 c) (inL_setLx 12 c)
    (fun j _ => by
      simp only [qX, List.length_singleton]; exact Nat.one_lt_two_pow (by have := one_le_w hw; omega))
    hnX
    (fun j r hj h1 h2 h3 => by
      have e := step_12d a p r h1.2.1 h1.1 (by rw [h2]; exact hj) (by rw [h2]; exact h3)
      rw [h1.2.2, h2] at e; exact e)
    (fun j r hj h1 h2 h3 h4 => by
      have e := step_12g a p r h1.2.1 h1.1 (by rw [h2]; exact hj) (by rw [h2, h3, h4]; omega)
      rw [h2] at e; exact e)
    (one_le_w hw) hCX (fun j _ s h => allSt_qX p.xa0 j s h)
noncomputable def sXe (c : ℕ) : PhS (oramM (withR a p)) O (LoopEnd p.nX (InL 12 c)) (Z 13 c) :=
  PhS.skip _ O _ _ (fun r => setLx (setPh r 13) 0)
    (fun r h => step_12e a p r h.1.2.1 h.1.1 (by rw [h.2.1]; omega))
    (fun r h => z_of (by omega) r h.1.2)
include hw in
theorem spR_props (c : ℕ) (r : Regs w 1021) (h : Z 13 c r) : Z 14 c (spR (setLx r 990)) := by
  have hD := disp_trans (disp_setLx (saveG (setLx r 990)) 0)
    (disp_trans (disp_saveG (setLx r 990)) (disp_setLx r 990))
  exact ⟨ph_set _ (by omega), by simp only [spR]; rw [lx_setPh, lx_setLx'],
    ok_setPh _ _ (ok_of_disp hD h.2.2)⟩
include hw in
theorem spR_det (c : ℕ) (r : Regs w 1021) (m : Mem w) (hp : Z 13 c r) :
    DetExec (oramM (withR a p)) O r m (spR (setLx r 990)) (svMem a.sbP r m 990) (svTr a.sbP 990) 991 := by
  have h := det_sv (oramM (withR a p)) O a.sbP spR hw r m (fun i _ => step_13 a p _
    (fun hd => hp.2.2.1 ((disp_setLx r i).dead.1 hd)) ((disp_setLx r i).ph.trans hp.1))
  rw [setLx_self r hp.2.1] at h
  exact h
noncomputable def sSpR (c : ℕ) : PhS (oramM (withR a p)) O (Z 13 c) (Z 14 c) :=
  PhS.det _ O _ _ 991 (fun r m => (spR (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))
    (fun r m hp => by dsimp only; exact spR_det a p O hw c r m hp) (fun r _ hp => spR_props hw c r hp)
noncomputable def sCA (c : ℕ) (hcc : COk (p.cA c)) :
    PhS (oramM (withR a p)) O (Z 14 c) (CE 15 (p.cA c) c) :=
  sCirc _ O hw 14 (by omega) p.cA c (fun r hd h => step_14 a p r hd h)
    (fun r hd h hg => by rw [step_15 a p r hd h]; simp only [cOp]; rw [if_pos hg]) hcc
include hw in
theorem i16_0 (c : ℕ) (r : Regs w 1021) (h : Ok c r) : I16 c 0 (setLv (setLx (setPh r 16) 0) 0) :=
  ⟨by rw [ph_setLv, (disp_setLx _ 0).ph, ph_set _ (by omega)], by rw [lx_setLv, lx_setLx'],
    lv_set _ (by have := Nat.two_pow_pos w; omega),
    ok_setLv _ _ (ok_of_disp (disp_setLx _ 0) (ok_setPh _ _ h))⟩
noncomputable def sCAe (c : ℕ) : PhS (oramM (withR a p)) O (CE 15 (p.cA c) c) (I16 c 0) :=
  sCEnd _ O 15 p.cA c (fun r => setLv (setLx (setPh r 16) 0) 0) (I16 c 0)
    (fun r hd h => step_15 a p r hd h) (fun r _ h => i16_0 hw c r h)
end seg
section bld
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w)
noncomputable def sCB (c : ℕ) (hcc : COk (p.cB c)) :
    PhS (oramM (withR a p)) O (Z 19 c) (CE 20 (p.cB c) c) :=
  sCirc _ O hw 19 (by omega) p.cB c (fun r hd h => step_19 a p r hd h)
    (fun r hd h hg => by rw [step_20 a p r hd h]; simp only [cOp]; rw [if_pos hg]) hcc
noncomputable def sCBe (c : ℕ) : PhS (oramM (withR a p)) O (CE 20 (p.cB c) c) (Z 21 c) :=
  sCEnd _ O 20 p.cB c (fun r => setLx (setPh r 21) 0) (Z 21 c)
    (fun r hd h => step_20 a p r hd h) (fun r _ h => z_of (by omega) r h)
include hw in
theorem bnx_props (c : ℕ) (x : Regs w 1021) (h : Ok c x) : phOf (bnx x) = 22 ∧ Ok c (bnx x) := by
  have hG := disp_setG (setPh (setIn x OblivHT.buildCmd) 22) 0
  have e : bnx x = setG (setPh (setIn x OblivHT.buildCmd) 22) 0 := rfl
  rw [e]
  exact ⟨hG.ph.trans (ph_set _ (by omega)), ok_of_disp hG (ok_setPh _ _ (ok_of_disp (disp_setIn _ _) h))⟩
include hw in
theorem bld_post (c : ℕ) (r : Regs w 1021) (h : Z 21 c r) (ri : Regs w 990) (k i : ℕ) :
    phOf (setLx (gpost (cBld a p c) (bnx (setLx (zW r 990) 990)) ri k) i) = 23 ∧
      Ok c (setLx (gpost (cBld a p c) (bnx (setLx (zW r 990) 990)) ri k) i) := by
  have hD : Disp (setLx (zW r 990) 990) r := disp_trans (disp_setLx _ 990) (disp_zW r le_rfl)
  obtain ⟨_, hok⟩ := bnx_props hw c _ (ok_of_disp hD h.2.2)
  set X := bnx (setLx (zW r 990) 990)
  set Y := setG (ext X ri) (gcnt X + k)
  have hY : Disp Y X := disp_trans (disp_setG _ _) (disp_ext (le_refl 990) X ri)
  have e : gpost (cBld a p c) X ri k = setLx (setPh Y 23) 0 := rfl
  rw [e]
  have hE := disp_trans (disp_setLx (setLx (setPh Y 23) 0) i) (disp_setLx (setPh Y 23) 0)
  exact ⟨hE.ph.trans (ph_set _ (by omega)), ok_of_disp hE (ok_setPh _ _ (ok_of_disp hY hok))⟩
noncomputable def sBld (fB : ℕ → ℕ) (c : ℕ) (hC : p.cCB (p.tj c) < 2 ^ w * 2 ^ w) :
    PhS (oramM (withR a p)) O (Z 21 c) (Z 24 c) :=
  PhS.bcall (oramM (withR a p)) (selR a p) (selR_spec a p) (selR_dep a p) O (Z 21 c) (Z 24 c)
    (cBld a p c) hC hw (a.csb (p.tj c)) (fB (p.tj c)) bnx (fun r => setLx (setPh r 24) 0) (fun _ h => h.2.1)
    (fun r h i hi => by
      have hD := disp_trans (disp_setLx (zW r i) i) (disp_zW r hi)
      exact step_21 a p _ (fun hd => h.2.2.1 (hD.dead.1 hd)) (hD.ph.trans h.1))
    (fun r h => by
      have hD : Disp (setLx (zW r 990) 990) r := disp_trans (disp_setLx _ 990) (disp_zW r le_rfl)
      obtain ⟨h22, hok⟩ := bnx_props hw c _ (ok_of_disp hD h.2.2)
      simp only [selR]; rw [if_neg (by omega), if_pos ⟨hok.1, h22⟩, hok.2])
    (fun r => by simp only [cBld, setLx, Function.update_self])
    (fun r h ri k i _ => by
      obtain ⟨h23, hok⟩ := bld_post a p hw c r h ri k i
      rw [step_23 a p _ hok.1 h23, hok.2])
    (fun r h ri k => z_of (by omega) _ (bld_post a p hw c r h ri k 990).2)
noncomputable def sCC (c : ℕ) (hcc : COk (p.cC c)) :
    PhS (oramM (withR a p)) O (Z 24 c) (CE 25 (p.cC c) c) :=
  sCirc _ O hw 24 (by omega) p.cC c (fun r hd h => step_24 a p r hd h)
    (fun r hd h hg => by rw [step_25 a p r hd h]; simp only [cOp]; rw [if_pos hg]) hcc
noncomputable def sCCe (c : ℕ) : PhS (oramM (withR a p)) O (CE 25 (p.cC c) c) (Z 26 c) :=
  sCEnd _ O 25 p.cC c (fun r => setLx (setPh r 26) 0) (Z 26 c)
    (fun r hd h => step_25 a p r hd h) (fun r _ h => z_of (by omega) r h)
include hw in
theorem bI_props (c : ℕ) (r : Regs w 1021) (h : Ok c r) : L0 27 c (bI r) := by
  have hD := disp_trans (disp_setMd (setPc (setLx (restoreG (setPh r 27)) 0) 0) 0)
    (disp_trans (disp_setPc (setLx (restoreG (setPh r 27)) 0) 0)
      (disp_trans (disp_setLx (restoreG (setPh r 27)) 0) (disp_restoreG (setPh r 27))))
  refine ⟨⟨hD.ph.trans (ph_set _ (by omega)), ok_of_disp hD (ok_setPh _ _ h)⟩, ?_, ?_, ?_⟩
  · simp only [bI]; rw [lx_setMd, lx_setPc, lx_setLx']
  · simp only [bI]; rw [pc_setMd, pc_setPc _ (by omega)]
  · simp only [bI]; rw [md_setMd _ (by omega)]
noncomputable def sZP (c : ℕ) : PhS (oramM (withR a p)) O (Z 26 c) (L0 27 c) :=
  PhS.det _ O _ _ 991 (fun r m => (bI (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))
    (fun r m hp => by
      dsimp only
      have h := det_ld (oramM (withR a p)) O a.sbP bI hw r m (fun i hi => by
        have hD := disp_trans (disp_setLx (ldW a.sbP r m i) i) (disp_ldW a.sbP r m hi)
        exact step_26 a p _ (fun hd => hp.2.2.1 (hD.dead.1 hd)) (hD.ph.trans hp.1))
      rw [setLx_self r hp.2.1] at h
      exact h)
    (fun r m hp => bI_props hw c _ (ok_of_disp (disp_trans (disp_setLx _ 990) (disp_ldW a.sbP r m le_rfl))
      hp.2.2))
noncomputable def sBl (fP c : ℕ) (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w) :
    PhS (oramM (withR a p)) O (L0 27 c) (LoopEnd (p.nB c + 1) (InL 27 c)) :=
  PhS.loop (oramM (withR a p)) O fP a.MP a.baseP a.SpP (p.CB c) a.NP a.hNP (qB p.bB) (gB p.src)
    (p.nB c + 1) (InL 27 c) (inL_stab 27 c) (inL_setLx 27 c)
    (fun j _ => lt_of_le_of_lt (show (qB (w := w) p.bB j).length ≤ 1 by cases j <;> simp [qB])
      (Nat.one_lt_two_pow (by have := one_le_w hw; omega)))
    hnB
    (fun j r hj h1 h2 h3 => by
      have e := step_27d a p r h1.2.1 h1.1 (by rw [h2, h1.2.2]; exact hj) (by rw [h2]; exact h3)
      rw [h1.2.2, h2] at e; exact e)
    (fun j r hj h1 h2 h3 h4 => by
      have e := step_27g a p r h1.2.1 h1.1 (by rw [h2, h1.2.2]; exact hj) (by rw [h2, h3, h4]; omega)
      rw [h2] at e; exact e)
    (one_le_w hw) hCB (fun j _ s h => allSt_qB p.bB j s h)
noncomputable def sBe (c : ℕ) :
    PhS (oramM (withR a p)) O (LoopEnd (p.nB c + 1) (InL 27 c)) (P11 c) :=
  PhS.skip _ O _ _ (fun r => setPh r 11)
    (fun r h => step_27e a p r h.1.2.1 h.1.1 (by rw [h.2.1, h.1.2.2]; omega))
    (fun r h => ⟨ph_set _ (by omega), ok_setPh _ _ h.1.2⟩)
end bld
section whole
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE : ℕ → ℕ) (c : ℕ)
  (H : RHyp a p c)
noncomputable def rbS : PhS (oramM (withR a p)) O (R10 c) (P11 c) :=
  (sEntR a p O H.hw c).comp ((sXl a p O H.hw fP c H.hnX H.hCX).comp ((sXe a p O H.hw c).comp
    ((sSpR a p O H.hw c).comp ((sCA a p O H.hw c H.hA).comp ((sCAe a p O H.hw c).comp
    ((PhS.chain (I16 c) (sLevX a p O H.hw fE H.hLw H.hcCE c) a.L).comp ((sXEnd a p O H.hw c).comp
    ((sCB a p O H.hw c H.hB).comp ((sCBe a p O H.hw c).comp ((sBld a p O H.hw fB c H.hcCB).comp
    ((sCC a p O H.hw c H.hC).comp ((sCCe a p O H.hw c).comp ((sZP a p O H.hw c).comp
    ((sBl a p O H.hw fP c H.hnB H.hCB).comp (sBe a p O H.hw c)))))))))))))))
end whole
section acc
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ) (c : ℕ)
  (H : AHyp a c)
noncomputable def accR (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true) :
    PhS (oramM (withR a p)) O (P0 c) (Halted (c + 1)) :=
  (accS (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII).comp
    ((sReb (withR a p) O H.hw (c + 1) hdue).comp
      ((rbS a p O fP fB fE (c + 1) Hr).comp (sAns (withR a p) O H.hw (c + 1))))
noncomputable def accX (Hr : a.due (c + 1) = true → RHyp a p (c + 1)) :
    PhS (oramM (withR a p)) O (P0 c) (Halted (c + 1)) :=
  if hd : a.due (c + 1) = true then accR a p O fP fB fE fC c H (Hr hd) hd
  else accF (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII
    (by simp only [Bool.not_eq_true] at hd; exact hd)
end acc
open Classical in
noncomputable def haltK (Q : Regs w 1021 → Prop) : Cont w := fun r m =>
  if Q r then PMF.pure (some (r, m, [])) else PMF.pure none
section oram
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
open Classical in
noncomputable def accFam (c : ℕ) : PhS (oramM (withR a p)) O (P0 c) (Halted (c + 1)) :=
  if h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)) then
    accX a p O fP fB fE fC c h.1 h.2
  else PhS.bot _ O _ _
end oram
end Headline.Rebuild
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw
variable {w : ℕ}
noncomputable def bindOut (G : Cont w) :
    Option (Regs w 1021 × Mem w × Trace) → PMF (Option (Regs w 1021 × Mem w × Trace))
  | none => PMF.pure none
  | some (r, m, t) => (G r m).map (Machine.appendOut t)
theorem bindOut_appendOut (G : Cont w) (t1 : Trace) (z : Option (Regs w 1021 × Mem w × Trace)) :
    bindOut G (Machine.appendOut t1 z) = (bindOut G z).map (Machine.appendOut t1) := by
  rcases z with _ | ⟨r, m, t⟩
  · simp [bindOut, Machine.appendOut, PMF.pure_map]
  · simp only [bindOut, Machine.appendOut, Option.map_some, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp
noncomputable def stopC : Cont w := fun r m => PMF.pure (some (r, m, []))
theorem bindOut_stop (o : Option (Regs w 1021 × Mem w × Trace)) :
    bindOut stopC o = PMF.pure o := by
  rcases o with _ | ⟨r, m, t⟩
  · rfl
  · simp [bindOut, stopC, PMF.pure_map, Machine.appendOut]
section lin
variable {N : Machine w 1021} {O : Oracle w}
def Lin {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) : Prop :=
  ∃ L : Cont w, (∀ r m, P r → ∀ r' m' t, some (r', m', t) ∈ (L r m).support → Q r') ∧
    ∀ G r m, P r → S.W G r m = (L r m).bind (bindOut G)
theorem Lin.comp {P Q R : Regs w 1021 → Prop} {s1 : PhS N O P Q} {s2 : PhS N O Q R}
    (h1 : Lin s1) (h2 : Lin s2) : Lin (s1.comp s2) := by
  obtain ⟨L1, q1, e1⟩ := h1
  obtain ⟨L2, q2, e2⟩ := h2
  refine ⟨fun r m => (L1 r m).bind (bindOut L2), ?_, ?_⟩
  · intro r m hp r' m' t h
    rw [PMF.mem_support_bind_iff] at h
    obtain ⟨o, ho, h⟩ := h
    rcases o with _ | ⟨r1, m1, t1⟩
    · simp [bindOut] at h
    · simp only [bindOut, PMF.support_map, Set.mem_image] at h
      obtain ⟨z, hz, hz'⟩ := h
      rcases z with _ | ⟨r2, m2, t2⟩
      · simp [Machine.appendOut] at hz'
      · simp only [Machine.appendOut, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz'
        obtain ⟨rfl, rfl, -⟩ := hz'
        exact q2 r1 m1 (q1 r m hp r1 m1 t1 ho) _ _ _ hz
  · intro G r m hp
    show s1.W (s2.W G) r m = _
    rw [e1 _ r m hp, PMF.bind_bind]
    refine bind_congr_supp' _ _ _ fun o ho => ?_
    rcases o with _ | ⟨r1, m1, t1⟩
    · simp [bindOut]
    · simp only [bindOut]
      rw [e2 G r1 m1 (q1 r m hp r1 m1 t1 ho), PMF.map_bind, PMF.bind_map]
      congr 1; funext z
      exact (bindOut_appendOut G t1 z).symm
theorem Lin.idS {P : Regs w 1021 → Prop} : Lin (PhS.idS (N := N) (O := O) P) := by
  refine ⟨stopC, fun r m hp r' m' t h => ?_, fun G r m _ => ?_⟩
  · simp only [stopC, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [h.1]; exact hp
  · show G r m = _
    simp only [stopC, PMF.pure_bind, bindOut, Machine.appendOut, List.nil_append, Prod.mk.eta]
    rw [show (fun x : Regs w 1021 × Mem w × Trace => x) = id from rfl, Option.map_id, PMF.map_id]
theorem Lin.det {P Q : Regs w 1021 → Prop} (k : ℕ) (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 (d r m).2.1 (d r m).2.2 k)
    (hQ : ∀ r m, P r → Q (d r m).1) : Lin (PhS.det N O P Q k d hd hQ) := by
  refine ⟨fun r m => PMF.pure (some ((d r m).1, (d r m).2.1, (d r m).2.2)), fun r m hp r' m' t h => ?_,
    fun G r m _ => ?_⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact hQ r m hp
  · rw [PMF.pure_bind]; rfl
theorem Lin.skip {P Q : Regs w 1021 → Prop} (u : Regs w 1021 → Regs w 1021)
    (hst : ∀ r, P r → N.step r = Access.skipOp (u r)) (hQ : ∀ r, P r → Q (u r)) :
    Lin (Access.PhS.skip N O P Q u hst hQ) :=
  Lin.det _ _ _ _
theorem Lin.bot {P Q : Regs w 1021 → Prop} : Lin (Access.PhS.bot N O P Q) :=
  ⟨fun _ _ => PMF.pure none, fun r m _ r' m' t h => by simp at h,
    fun G r m _ => by rw [PMF.pure_bind]; rfl⟩
theorem Lin.chain (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1)))
    (h : ∀ j, Lin (s j)) : ∀ n, Lin (PhS.chain I s n)
  | 0 => Lin.idS
  | n + 1 => Lin.comp (Lin.chain I s h n) (h n)
end lin
section dop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (p : List (LIns (DS w) w)) (InD : Regs w 1021 → Prop)
  (hInD : ∀ r r', Stab r r' → InD r' → InD r)
  (hst : ∀ r, InD r → (pcOf r < p.length ∨ mdOf r = 1) → N.step r = dopOp MP base Sp C NP hNP p r)
  (hw : 1 ≤ w) (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) p s)
theorem dkG_bindOut (G : Cont w) (r : Regs w 1021) (m : Mem w)
    (o : Option (Regs w 960 × Mem w × Hist w)) :
    dkG base Sp C G p r m o = (dkG base Sp C stopC p r m o).bind (bindOut G) := by
  rcases o with _ | ⟨rP, mP, hs⟩
  · simp [dkG, bindOut]
  · simp only [dkG]
    split_ifs
    · simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
        List.append_nil]
    · rw [PMF.pure_bind]; rfl
theorem Lin.dop : Lin (PhS.dop N O fP MP base Sp C NP hNP p InD hInD hst hw hlen hC hI) := by
  refine ⟨fun r m => (pexec MP O fP NP hNP p (getDS r) (rd hP r) (view base Sp m)).bind
    (dkG base Sp C stopC p r m), ?_, fun G r m _ => ?_⟩
  · intro r m hp r' m' t h
    rw [PMF.mem_support_bind_iff] at h
    obtain ⟨o, -, h⟩ := h
    rcases o with _ | ⟨rP, mP, hs⟩
    · simp [dkG] at h
    · simp only [dkG] at h
      split_ifs at h
      · simp only [stopC, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Machine.appendOut,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        obtain ⟨d1, d2, d3⟩ := dctl_props p r hs (by rw [hp.2.1]; simpa using hlen)
        exact ⟨hInD _ _ (stab_ext _ _) (hInD _ _ d1 hp.1), by rw [pc_ext, d2, hp.2.1, Nat.zero_add],
          by rw [md_ext]; exact d3 hp.2.2⟩
      · simp at h
  · show (pexec MP O fP NP hNP p (getDS r) (rd hP r) (view base Sp m)).bind (dkG base Sp C G p r m) = _
    rw [PMF.bind_bind]
    congr 1; funext o
    exact dkG_bindOut base Sp C p G r m o
end dop
section comb
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (CCall.ldW sb r mem i) i) = CCall.ldOp sb nxt (setLx (CCall.ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (CCall.ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (CCall.ldW sb r mem 990) 990)) ri k) i) =
      CCall.svOp sb nxt2 (setLx (gpost c (nxt (setLx (CCall.ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (CCall.ldW sb r mem 990) 990)) ri k) 990)))
theorem Lin.ccall :
    Lin (PhS.ccall N sel hsel hdep O Pc Qc c hC hw sb f nxt nxt2 hx hL hselL hret hS hQ) := by
  refine ⟨fun r m => ccWG O c sb nxt2 stopC (nxt (setLx (CCall.ldW sb r m 990) 990)) m f, ?_,
    fun G r m _ => ?_⟩
  · intro r m hp r' m' t h
    simp only [ccWG, PMF.mem_support_bind_iff] at h
    obtain ⟨o, -, h⟩ := h
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp at h
    · simp only at h
      split_ifs at h
      · simp only [stopC, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Machine.appendOut,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact hQ r m hp ri ti.length
      · simp at h
  · show ccWG O c sb nxt2 G (nxt (setLx (CCall.ldW sb r m 990) 990)) m f = _
    simp only [ccWG, PMF.bind_bind]
    congr 1; funext o
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp [bindOut]
    · simp only
      split_ifs
      · simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
          List.append_nil]
      · rw [PMF.pure_bind]; rfl
end comb
section acc
open Headline.Access
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ)
  (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
theorem lin_sLev (j : ℕ) : Lin (sLev a O hw fC hLw hcC c j) := by
  unfold sLev
  split_ifs
  · exact Lin.comp (Lin.skip _ _ _) (by unfold sCall; apply Lin.ccall)
  · exact Lin.skip _ _ _
  · exact Lin.bot
theorem lin_sLoop : Lin (sLoop a O hw fC hLw hcC c) :=
  Lin.comp (Lin.chain _ _ (lin_sLev a O hw fC hLw hcC c) a.L) (Lin.skip _ _ _)
theorem lin_accS (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    Lin (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII) :=
  Lin.comp (Lin.skip _ _ _) (Lin.comp (by unfold sLk; apply Lin.dop) (Lin.comp (Lin.skip _ _ _)
    (Lin.comp (Lin.det _ _ _ _) (Lin.comp (lin_sLoop a O hw fC hLw hcC c) (Lin.comp (Lin.det _ _ _ _)
      (Lin.comp (by unfold sIn; apply Lin.dop) (Lin.skip _ _ _)))))))
theorem lin_accF (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
    (hdue : a.due (c + 1) = false) :
    Lin (accF a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII hdue) :=
  Lin.comp (lin_accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII)
    (Lin.comp (Lin.skip _ _ _) (Lin.skip _ _ _))
end acc
section obs
variable (bP SpP sbP : ℕ)
def kapR (e : ℕ) (r : Regs w 1021) : Regs w 1021 := fun i =>
  if e ≤ i.val ∧ i.val < 3 then Word.zero w else r i
def kapM (m : Mem w) : Mem w := fun x => if sbP ≤ x ∧ x < sbP + 990 then Word.zero w else m x
theorem kap_jr (e : ℕ) {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} (h : JR bP SpP sbP (.win e) rh mh rP mP r m) :
    kapR e r = kapR e (inst bP SpP sbP (.win e) rh mh rP mP).1 ∧
      kapM sbP m = kapM sbP (inst bP SpP sbP (.win e) rh mh rP mP).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨funext fun i => ?_, funext fun x => ?_⟩
  · simp only [kapR, inst, PForm.instR]
    by_cases hi : e ≤ i.val ∧ i.val < 3
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi]
      by_cases h3' : 3 ≤ i.val ∧ i.val < 963
      · rw [dif_pos h3']; exact h3 i h3'
      · rw [dif_neg h3']
        by_cases hl : i.val < 3
        · exact h2 i (by omega) hl
        · exact h1 i (by omega)
  · simp only [kapM, inst]
    split_ifs with hx
    · rfl
    · exact h4 x (by omega)
theorem jr_kap (e : ℕ) {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} :
    JR bP SpP sbP (.win e) rh mh rP mP r m ↔ JR bP SpP sbP (.win e) rh mh rP mP (kapR e r) (kapM sbP m) := by
  have k1 : ∀ i : Fin (1021 + 3), ¬ (e ≤ i.val ∧ i.val < 3) → kapR e r i = r i := fun i hi => by
    simp only [kapR]; rw [if_neg hi]
  have k2 : ∀ x, (x < sbP ∨ sbP + 990 ≤ x) → kapM sbP m x = m x := fun x hx => by
    simp only [kapM]; rw [if_neg (by omega)]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi => ?_, fun i hi h3' => ?_, fun i hi => ?_, fun x hx => ?_⟩
    · rw [k1 i (by omega)]; exact h1 i hi
    · rw [k1 i (by omega)]; exact h2 i hi h3'
    · rw [k1 i (by omega)]; exact h3 i hi
    · rw [k2 x hx]; exact h4 x hx
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi => ?_, fun i hi h3' => ?_, fun i hi => ?_, fun x hx => ?_⟩
    · rw [← k1 i (by omega)]; exact h1 i hi
    · rw [← k1 i (by omega)]; exact h2 i hi h3'
    · rw [← k1 i (by omega)]; exact h3 i hi
    · rw [← k2 x hx]; exact h4 x hx
noncomputable def kapC (e : ℕ) : Cont w := fun r m => PMF.pure (some (kapR e r, kapM sbP m, []))
theorem kapC_jins (e : ℕ) (Q : Regs w 1021 → Prop) : JIns bP SpP sbP (.win e) Q (kapC sbP e) := by
  intro rh mh rP mP r m _ hJ _
  obtain ⟨e1, e2⟩ := kap_jr bP SpP sbP e hJ
  simp only [kapC, e1, e2]
noncomputable def kernF {β : Type} (md : Md) (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)) :
    Option (CS w × Regs w 960 × Mem w × Hist w) → PMF (Option β)
  | some ((some (rh, mh, t), _), rP, mP, _) =>
    F (some ((inst bP SpP sbP md rh mh rP mP).1, (inst bP SpP sbP md rh mh rP mP).2, t))
  | _ => PMF.pure none
def OInv {β : Type} (md : Md) (Q : Regs w 1021 → Prop)
    (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)) : Prop :=
  F none = PMF.pure none ∧ ∀ rh mh rP mP r m t, JR bP SpP sbP md rh mh rP mP r m → HZ SpP mP →
    Q (inst bP SpP sbP md rh mh rP mP).1 →
      F (some (r, m, t)) = F (some ((inst bP SpP sbP md rh mh rP mP).1,
        (inst bP SpP sbP md rh mh rP mP).2, t))
variable (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021} {O : Oracle w}
theorem lin_stop {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} (hL : Lin S) (r : Regs w 1021) (m : Mem w)
    (hp : P r) : ∃ L : PMF (Option (Regs w 1021 × Mem w × Trace)),
      (∀ r' m' t, some (r', m', t) ∈ L.support → Q r') ∧ S.W stopC r m = L ∧
        ∀ G, S.W G r m = L.bind (bindOut G) := by
  obtain ⟨L, hq, hW⟩ := hL
  refine ⟨L r m, hq r m hp, ?_, fun G => hW G r m hp⟩
  rw [hW stopC r m hp]
  conv_rhs => rw [← PMF.bind_pure (L r m)]
  congr 1; funext o; exact bindOut_stop o
def kapO (e : ℕ) : Option (Regs w 1021 × Mem w × Trace) → Option (Regs w 1021 × Mem w × Trace) :=
  Option.map fun z => (kapR e z.1, kapM sbP z.2.1, z.2.2)
theorem bindOut_kapC (e : ℕ) (o : Option (Regs w 1021 × Mem w × Trace)) :
    bindOut (kapC sbP e) o = PMF.pure (kapO sbP e o) := by
  rcases o with _ | ⟨r, m, t⟩
  · rfl
  · simp [bindOut, kapC, kapO, PMF.pure_map, Machine.appendOut]
end obs
section fin
open Headline.Access
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
theorem dueU_hu (r r' : Regs w 1021) (h : HiEq r r') : HiEq (dueU a r) (dueU a r') := by
  have d := disp_hiEq h
  intro i hi
  simp only [dueU, d.ctr]
  split_ifs <;> simp only [CCall.setPh, Function.update_apply] <;> split_ifs <;> first | rfl | exact h i hi
theorem dueU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (hi : i.val < 963) : dueU a r i = r i := by
  simp only [dueU]
  split_ifs <;> simp only [CCall.setPh] <;> rw [Function.update_of_ne (ne_hi i CCall.phR hi (by decide))]
theorem qi_P11 (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (P11 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, e5⟩ := hi_reads h
    exact ⟨e1 ▸ hq.1, e5 c hq.2⟩
theorem halted_agree {c : ℕ} {r r' : Regs w 1021}
    (h : ∀ i : Fin (1021 + 3), (i.val < 2 ∨ 963 ≤ i.val) → r i = r' i) (hq : Halted c r) :
    Halted c r' := by
  obtain ⟨e1, -, -, -, e5⟩ := hi_reads (fun i hi => h i (Or.inr hi) : HiEq r r')
  exact ⟨e1 ▸ hq.1, by rw [← h 1 (Or.inl (by decide))]; exact hq.2.1, e5 c hq.2.2⟩
theorem inst_agree (rh : Regs w 1021) (mh : Mem w) (rP : Regs w 960) (mP : Mem w) (e : ℕ)
    (i : Fin (1021 + 3)) (hi : i.val < 3 ∨ 963 ≤ i.val) :
    (inst a.baseP a.SpP a.sbP (.win e) rh mh rP mP).1 i = rh i := by
  simp only [inst, PForm.instR]; rw [dif_neg (by omega)]
theorem qi_halted (c : ℕ) : QI a.baseP a.SpP a.sbP (.win 2) (Halted (w := w) c) := by
  intro rh mh rP mP r m hJ hq
  refine halted_agree (fun i hi => ?_) hq
  rw [inst_agree a rh mh rP mP 2 i (by omega)]
  rcases hi with hi | hi
  · exact hJ.2.1 i hi (by omega)
  · exact hJ.1 i hi
theorem ansU_lo (r : Regs w 1021) (i : Fin (1021 + 3)) (h3 : 3 ≤ i.val) (hi : i.val < 963) :
    ansU r i = r i := by
  simp only [ansU, CCall.setPh]
  rw [Function.update_of_ne (ne_hi i CCall.phR hi (by decide)),
    Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
    Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
theorem ansU_0 (r : Regs w 1021) : ansU r 0 = r anR := by
  simp only [ansU, CCall.setPh]
  rw [Function.update_of_ne (show (0 : Fin (1021 + 3)) ≠ CCall.phR by decide),
    Function.update_of_ne (show (0 : Fin (1021 + 3)) ≠ 1 by decide), Function.update_self]
theorem ansU_1 (r : Regs w 1021) : ansU r 1 = Word.ofNat w (2 ^ w - 1) := by
  simp only [ansU, CCall.setPh]
  rw [Function.update_of_ne (show (1 : Fin (1021 + 3)) ≠ CCall.phR by decide), Function.update_self]
theorem jr_ans {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021}
    {m : Mem w} (hJ : JR a.baseP a.SpP a.sbP (.win 0) rh mh rP mP r m) :
    JR a.baseP a.SpP a.sbP (.win 2) (ansU rh) mh rP mP (ansU r) m := by
  obtain ⟨h1, -, h3, h4⟩ := hJ
  have key : ∀ i : Fin (1021 + 3), (i.val < 2 ∨ 963 ≤ i.val) → ansU r i = ansU rh i := by
    intro i hi
    rcases hi with hi | hi
    · obtain h0 | h1' : i.val = 0 ∨ i.val = 1 := by omega
      · have e : i = 0 := Fin.ext (by simp [h0])
        subst e
        rw [ansU_0, ansU_0]
        exact h1 _ (by decide)
      · have e : i = 1 := Fin.ext (by simp [h1'])
        subst e
        rw [ansU_1, ansU_1]
    · simp only [ansU, CCall.setPh]
      by_cases hp : i = CCall.phR
      · subst hp; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hp, Function.update_of_ne hp,
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
        exact h1 i hi
  refine ⟨fun i hi => key i (Or.inr hi), fun i hi _ => key i (Or.inl hi), fun i h => ?_, h4⟩
  rw [ansU_lo r i h.1 h.2]; exact h3 i h
end fin
section mrun
open Headline.Access Headline.Rebuild
theorem cntQ_liftH (p : List (PIns (CS w) w)) : cntQ (p.map liftH) = cntQ p := by
  induction p with
  | nil => rfl
  | cons i p ih => cases i <;> simp [liftH, cntQ, ih]
end mrun
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section mon
variable {N : Machine w 1021} {O : Oracle w}
theorem Lin.of_mon {P Q : Regs w 1021 → Prop} {S : PhS N O P Q}
    (h : ∀ G r m, P r → S.W G r m = (S.W stopC r m).bind (bindOut G)) : Lin S := by
  refine ⟨S.W stopC, fun r m hp r' m' t hy => ?_, h⟩
  by_contra hq
  have hle := S.mono stopC (Rebuild.haltK Q) (fun r m hq' => by
    simp only [stopC, Rebuild.haltK]; rw [if_pos hq']; exact leS_refl _) r m hp
  rw [h (Rebuild.haltK Q) r m hp] at hle
  have h1 := hle (r', m', t)
  rw [PMF.bind_apply] at h1
  have h0 : ∀ z, bindOut (Rebuild.haltK Q) z (some (r', m', t)) = 0 := by
    intro z
    rcases z with _ | ⟨r'', m'', t''⟩
    · simp [bindOut]
    · simp only [bindOut, Rebuild.haltK]
      split_ifs with hq''
      · simp only [PMF.pure_map, Machine.appendOut, Option.map_some, List.append_nil, PMF.pure_apply,
          Option.some.injEq, Prod.mk.injEq]
        rw [if_neg]
        rintro ⟨rfl, -, -⟩; exact hq hq''
      · simp [PMF.pure_map, Machine.appendOut]
  simp only [h0, mul_zero, tsum_zero, nonpos_iff_eq_zero] at h1
  exact (PMF.mem_support_iff _ _).1 hy h1
end mon
theorem mon_pcWG (O : Oracle w) (c : GCallS w 990) (tpre : Trace)
    (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (G : Cont w) (rL : Regs w 1021)
    (memL : Mem w) (f : ℕ) :
    pcWG O c tpre post G rL memL f = (pcWG O c tpre post stopC rL memL f).bind (bindOut G) := by
  simp only [pcWG, PMF.bind_bind]
  congr 1; funext o
  rcases o with _ | ⟨ri, mi, ti⟩
  · simp [bindOut]
  · simp only
    split_ifs
    · simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
        List.append_nil]
    · rw [PMF.pure_bind]; rfl
theorem bind_bindOut_map (G : Cont w) (t : Trace) (μ : PMF (Option (Regs w 1021 × Mem w × Trace))) :
    (μ.bind (bindOut G)).map (Machine.appendOut t) = (μ.map (Machine.appendOut t)).bind (bindOut G) := by
  rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext z
  exact (bindOut_appendOut G t z).symm
theorem mon_glK (X Y G : Cont w) (hXY : ∀ r m, X r m = (Y r m).bind (bindOut G)) (g : GOp w) (j : ℕ)
    (r : Regs w 1021) (m : Mem w) : glK X g j r m = (glK Y g j r m).bind (bindOut G) := by
  cases g with
  | rd a u => simp only [glK]; rw [hXY, bind_bindOut_map]
  | wr a v => simp only [glK]; rw [hXY, bind_bindOut_map]
  | nop => simp only [glK]; rw [hXY]
section pcall
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (P Q : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (kpre kpost f : ℕ)
  (pre : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpre : ∀ r m, P r → DetExec N O r m (pre r m).1 (pre r m).2.1 (pre r m).2.2 kpre)
  (hselL : ∀ r m, P r → sel (pre r m).1 = some c)
  (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpost : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w),
    DetExec N O (gpost c (pre r m).1 ri k) m' (post (gpost c (pre r m).1 ri k) m').1
      (post (gpost c (pre r m).1 ri k) m').2.1 (post (gpost c (pre r m).1 ri k) m').2.2 kpost)
  (hQ : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w), Q (post (gpost c (pre r m).1 ri k) m').1)
theorem lin_pcall :
    Lin (PhS.pcall N sel hsel hdep O P Q c hC kpre kpost f pre hpre hselL post hpost hQ) :=
  Lin.of_mon fun G _ _ _ => mon_pcWG O c _ post G _ _ f
end pcall
section loop
variable (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
theorem mon_lpWG (G : Cont w) : ∀ (k j : ℕ) (r : Regs w 1021) (m : Mem w),
    lpWG O fP MP base Sp C NP hNP q g G k j r m =
      (lpWG O fP MP base Sp C NP hNP q g stopC k j r m).bind (bindOut G) := by
  intro k
  induction k with
  | zero =>
    intro j r m
    simp only [lpWG, stopC, PMF.pure_bind, bindOut, appendOut_nil, PMF.map_id]
  | succ k ih =>
    intro j r m
    simp only [lpWG, PMF.bind_bind]
    congr 1; funext o
    rw [dkG_bindOut base Sp C (q j) (fun r' m' => glK (lpWG O fP MP base Sp C NP hNP q g G k (j + 1)) (g j) j r' m')
      r m o, dkG_bindOut base Sp C (q j)
        (fun r' m' => glK (lpWG O fP MP base Sp C NP hNP q g stopC k (j + 1)) (g j) j r' m') r m o,
      PMF.bind_bind]
    congr 1; funext z
    rcases z with _ | ⟨r1, m1, t1⟩
    · simp [bindOut]
    · simp only [bindOut]
      rw [mon_glK _ _ G (fun r m => ih (j + 1) r m) (g j) j r1 m1, bind_bindOut_map]
end loop
section acc
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
theorem lin_sCirc (N : Machine w 1021) (hw : 990 < 2 ^ w) (k : ℕ) (hk : k + 1 < 2 ^ w)
    (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (hz : ∀ r, ¬ IsDead r → phOf r = k → N.step r = zC k r)
    (hcs : ∀ r, ¬ IsDead r → phOf r = k + 1 →
      (PerfORAM.EmbedR.gateAt (cf (ctrOf r)) (PerfORAM.EmbedR.idx r)).isSome = true →
      N.step r = PerfORAM.EmbedR.embedStep (cf (ctrOf r)) r)
    (hcc : COk (cf c)) : Lin (sCirc N O hw k hk cf c hz hcs hcc) := by
  unfold sCirc
  refine Lin.of_mon fun G r m _ => ?_
  dsimp only [PhS.circ]
  rw [PMF.bind_bind]
  congr 1; funext t
  simp only [stopC, PMF.pure_map, PMF.pure_bind, bindOut, Machine.appendOut, Option.map_some,
    List.append_nil]
theorem lin_sCEnd (N : Machine w 1021) (k : ℕ) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (nx : Regs w 1021 → Regs w 1021) (Q : Regs w 1021 → Prop)
    (hs : ∀ r, ¬ IsDead r → phOf r = k → N.step r = cOp (cf (ctrOf r)) nx r)
    (hQ : ∀ r, phOf r = k → Ok c r → Q (nx r)) : Lin (sCEnd N O k cf c nx Q hs hQ) :=
  Lin.skip _ _ _
theorem lin_sLevX (hw : 990 < 2 ^ w) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
    (c j : ℕ) : Lin (sLevX a p O hw fE hLw hcCE c j) := by
  unfold sLevX
  split_ifs
  · refine Lin.comp (Lin.skip _ _ _) ?_
    unfold sExt PhS.ecall
    apply lin_pcall
  · exact Lin.skip _ _ _
  · exact Lin.bot
theorem lin_rbS (c : ℕ) (H : RHyp a p c) : Lin (rbS a p O fP fB fE c H) := by
  refine Lin.comp (Lin.skip _ _ _) (Lin.comp ?_ (Lin.comp (Lin.skip _ _ _) (Lin.comp (Lin.det _ _ _ _)
    (Lin.comp (lin_sCirc O _ _ _ _ _ _ _ _ _) (Lin.comp (lin_sCEnd O _ _ _ _ _ _ _ _) (Lin.comp
      (Lin.chain _ _ (lin_sLevX a p O fE H.hw H.hLw H.hcCE c) a.L) (Lin.comp (Lin.skip _ _ _)
        (Lin.comp (lin_sCirc O _ _ _ _ _ _ _ _ _) (Lin.comp (lin_sCEnd O _ _ _ _ _ _ _ _) (Lin.comp ?_
          (Lin.comp (lin_sCirc O _ _ _ _ _ _ _ _ _) (Lin.comp (lin_sCEnd O _ _ _ _ _ _ _ _) (Lin.comp (Lin.det _ _ _ _)
            (Lin.comp ?_ (Lin.skip _ _ _)))))))))))))))
  · exact Lin.of_mon fun G r m _ => mon_lpWG O fP a.MP a.baseP a.SpP (p.CX c) a.NP a.hNP (qX p.xa0)
      (gX p.xout) G p.nX 0 r m
  · unfold sBld PhS.bcall
    apply lin_pcall
  · exact Lin.of_mon fun G r m _ => mon_lpWG O fP a.MP a.baseP a.SpP (p.CB c) a.NP a.hNP (qB p.bB)
      (gB p.src) G (p.nB c + 1) 0 r m
theorem lin_accR (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true) :
    Lin (accR a p O fP fB fE fC c H Hr hdue) :=
  Lin.comp (lin_accS (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII)
    (Lin.comp (Lin.skip _ _ _) (Lin.comp (lin_rbS a p O fP fB fE (c + 1) Hr) (Lin.skip _ _ _)))
theorem lin_accX (c : ℕ) (H : AHyp a c) (Hr : a.due (c + 1) = true → RHyp a p (c + 1)) :
    Lin (accX a p O fP fB fE fC c H Hr) := by
  unfold accX
  split_ifs with hd
  · exact lin_accR a p O fP fB fE fC c H (Hr hd) hd
  · exact lin_accF (withR a p) O H.hw fP fC H.hLw H.hcC c H.hc H.hCP H.hlL H.hlI H.hIL H.hII _
theorem lin_accFam (c : ℕ) : Lin (accFam a p O fP fB fE fC c) := by
  unfold accFam
  split_ifs with h
  · exact lin_accX a p O fP fB fE fC c h.1 h.2
  · exact Lin.bot
end acc
theorem hm_setPc (k : ℕ) : HiMap (w := w) fun r => setPc r k :=
  HiMap.upd _ (by decide) _ fun _ _ _ => rfl
theorem hm_setMd (k : ℕ) : HiMap (w := w) fun r => setMd r k :=
  HiMap.upd _ (by decide) _ fun _ _ _ => rfl
theorem hm_saveG : HiMap (w := w) Access.saveG := by
  refine ⟨fun r r' h i hi => ?_, fun r i hi => ?_⟩
  · simp only [Access.saveG, Function.update_apply]
    split_ifs <;> first | rfl | exact h _ (by decide) | exact h i hi
  · simp only [Access.saveG]
    rw [Function.update_of_ne (ne_hi i _ hi (by decide)), Function.update_of_ne (ne_hi i _ hi (by decide))]
theorem hm_restoreG : HiMap (w := w) Access.restoreG := by
  refine ⟨fun r r' h i hi => ?_, fun r i hi => ?_⟩
  · simp only [Access.restoreG, Function.update_apply]
    split_ifs <;> first | rfl | exact h _ (by decide) | exact h i hi
  · simp only [Access.restoreG]
    rw [Function.update_of_ne (ne_hi i _ hi (by decide)), Function.update_of_ne (ne_hi i _ hi (by decide))]
section rpf
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
theorem qi_R10 (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (R10 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem qi_ph10 (md : Md) (c : ℕ) :
    QI a.baseP a.SpP a.sbP md (fun r : Regs w 1021 => phOf r = 10 ∧ Ok c r) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem qi_L0 (md : Md) (k c : ℕ) : QI a.baseP a.SpP a.sbP md (L0 (w := w) k c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, -, e4, e5, e6, -⟩ := hiR h c
    exact ⟨⟨e1 ▸ hq.1.1, e6.1 hq.1.2⟩, e2 ▸ hq.2.1, e4 ▸ hq.2.2.1, e5 ▸ hq.2.2.2⟩
theorem qi_P11' (md : Md) (c : ℕ) : QI a.baseP a.SpP a.sbP md (P11 (w := w) c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem hm_r10U : HiMap (w := w) r10U :=
  (hm_setMd 0).comp ((hm_setPc 0).comp ((hm_setLx 0).comp (hm_setPh 12)))
theorem hm_spR : HiMap (w := w) spR := (hm_setPh 14).comp ((hm_setLx 0).comp hm_saveG)
theorem hm_bI : HiMap (w := w) bI :=
  (hm_setMd 0).comp ((hm_setPc 0).comp ((hm_setLx 0).comp (hm_restoreG.comp (hm_setPh 27))))
end rpf
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
theorem hm_setDS (s : DS w) : HiMap (w := w) fun r => setDS r s := by
  refine ⟨fun r r' h i hi => ?_, fun r i hi => ?_⟩
  · simp only [setDS]
    split_ifs
    · rfl
    · exact h i hi
  · simp only [setDS]; rw [dif_neg (by omega)]
theorem hm_nxL (j : ℕ) (s : DS w) : HiMap (w := w) fun r => nxL r j s :=
  (hm_setPc 0).comp ((hm_setLx (j + 1)).comp (hm_setDS s))
section glue
def GAv (bP SpP sbP : ℕ) : GOp w → Prop
  | .rd a _ => (a < bP ∨ bP + SpP ≤ a) ∧ (a < sbP ∨ sbP + 990 ≤ a)
  | .wr a _ => (a < bP ∨ bP + SpP ≤ a) ∧ (a < sbP ∨ sbP + 990 ≤ a)
  | .nop => True
theorem glS_det (N : Machine w 1021) (O : Oracle w) (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w)
    (hs : N.step r = glOp g j r) :
    DetExec N O r m (Flat.glS g j r m).1 (Flat.glS g j r m).2.1 (Flat.glS g j r m).2.2 1 := by
  cases g with
  | rd a u => exact DetExec.read hs (DetExec.refl _ _)
  | wr a v => exact DetExec.write hs (DetExec.refl _ _)
  | nop => exact DetExec.skip hs (DetExec.refl _ _)
theorem glS_fst (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w) :
    ∃ s, (Flat.glS g j r m).1 = nxL r j s := by
  cases g with
  | rd a u => exact ⟨_, rfl⟩
  | wr a v => exact ⟨_, rfl⟩
  | nop => exact ⟨_, rfl⟩
theorem glK_eq (X : Cont w) (g : GOp w) (j : ℕ) (r : Regs w 1021) (m : Mem w) :
    glK X g j r m = (X (Flat.glS g j r m).1 (Flat.glS g j r m).2.1).map
      (Machine.appendOut (Flat.glS g j r m).2.2) := by
  cases g with
  | rd a u => rfl
  | wr a v => rfl
  | nop => simp only [glK, Flat.glS, appendOut_nil, PMF.map_id]
noncomputable def PhS.glue (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop) (g : GOp w)
    (j : ℕ) (hs : ∀ r, P r → N.step r = glOp g j r) (hQ : ∀ r m, P r → Q (Flat.glS g j r m).1) :
    PhS N O P Q :=
  PhS.det N O P Q 1 (fun r m => Flat.glS g j r m) (fun r m hp => glS_det N O g j r m (hs r hp)) hQ
variable (bP SpP sbP : ℕ)
theorem jr_upd {e : ℕ} {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} (hJ : JR bP SpP sbP (.win e) rh mh rP mP r m) (a : ℕ)
    (ha : a < bP ∨ bP + SpP ≤ a) (v : Word w) :
    JR bP SpP sbP (.win e) rh (Function.update mh a v) rP mP r (Function.update m a v) := by
  refine ⟨hJ.1, hJ.2.1, hJ.2.2.1, fun x hx => ?_⟩
  by_cases hxa : x = a
  · subst hxa
    simp only [merge, Function.update_self]
    rw [if_neg (by omega)]
  · rw [Function.update_of_ne hxa, hJ.2.2.2 x hx]
    simp only [merge]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hxa]
theorem jr_glue (g : GOp w) (j : ℕ) (hg : GAv bP SpP sbP g) {rh : Regs w 1021} {mh : Mem w}
    {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP (.win 0) rh mh rP mP r m) :
    JR bP SpP sbP (.win 0) (Flat.glS g j rh mh).1 (Flat.glS g j rh mh).2.1 rP mP (Flat.glS g j r m).1
      (Flat.glS g j r m).2.1 ∧ (Flat.glS g j r m).2.2 = (Flat.glS g j rh mh).2.2 := by
  have hD : getDS r = getDS rh := getDS_hi hJ.1
  have hm : ∀ a, (a < bP ∨ bP + SpP ≤ a) → (a < sbP ∨ sbP + 990 ≤ a) → m a = mh a := fun a h1 h2 => by
    rw [hJ.2.2.2 a h2]; simp only [merge]; rw [if_neg (by omega)]
  cases g with
  | rd a u =>
    simp only [Flat.glS]
    rw [hD, hm a hg.1 hg.2]
    exact ⟨jr_skip bP SpP sbP (.win 0) _ (hm_nxL j _).1 (hm_nxL j _).2 hJ, trivial⟩
  | wr a v =>
    simp only [Flat.glS]
    rw [hD]
    exact ⟨jr_upd bP SpP sbP (jr_skip bP SpP sbP (.win 0) _ (hm_nxL j _).1 (hm_nxL j _).2 hJ) a hg.1 _,
      trivial⟩
  | nop =>
    simp only [Flat.glS]
    rw [hD]
    exact ⟨jr_skip bP SpP sbP (.win 0) _ (hm_nxL j _).1 (hm_nxL j _).2 hJ, trivial⟩
end glue
section loop
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
def LI (j : ℕ) (r : Regs w 1021) : Prop := (InP r ∧ lxOf r = j) ∧ pcOf r = 0 ∧ mdOf r = 0
theorem lx_stab {r r' : Regs w 1021} (h : Stab r r') : lxOf r = lxOf r' := by
  unfold lxOf; rw [h lxR (by decide) (by decide) (by decide) (by decide) (by decide)]
include hInP in
theorem inDj_stab (j : ℕ) (r r' : Regs w 1021) (h : Stab r r') (h' : InP r' ∧ lxOf r' = j) :
    InP r ∧ lxOf r = j :=
  ⟨hInP _ _ h h'.1, (lx_stab h).trans h'.2⟩
include hInP hInX hn in
theorem glue_LI (j : ℕ) (hj : j < n) (r : Regs w 1021) (m : Mem w)
    (h : (InP r ∧ lxOf r = j) ∧ pcOf r = (q j).length ∧ mdOf r = 0) :
    LI InP (j + 1) (Flat.glS (g j) j r m).1 := by
  obtain ⟨s, hs⟩ := glS_fst (g j) j r m
  rw [hs]
  exact ⟨⟨inP_nxL InP hInP hInX r j s h.1.1, lx_nxL r (by omega) s⟩, pc_nxL r j s,
    by rw [md_nxL]; exact h.2.2⟩
include bP SpP MP fP NP hNP hInP hInX hlen hn hst hgl hw hC hI in
noncomputable def itP (j : ℕ) (hj : j < n) : PhS N O (LI InP j) (LI InP (j + 1)) :=
  (PhS.dop N O fP MP bP SpP C NP hNP (q j) (fun r => InP r ∧ lxOf r = j) (inDj_stab InP hInP j)
    (fun r h h' => hst j r hj h.1 h.2 h') hw (hlen j hj) hC (hI j hj)).comp
    (PhS.glue N O _ _ (g j) j (fun r h => hgl j r hj h.1.1 h.1.2 h.2.1 h.2.2)
      (fun r m h => glue_LI q g n InP hInP hInX hn j hj r m h))
include bP SpP MP fP NP hNP hInP hInX hlen hn hst hgl hw hC hI in
noncomputable def itS (j : ℕ) : PhS N O (LI InP j) (LI InP (j + 1)) :=
  if hj : j < n then itP bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI j hj
  else Access.PhS.bot N O _ _
include hInP hInX hlen hn hst hgl hw hC hI in
theorem itS_W (j : ℕ) (hj : j < n) (G : Cont w) (k : ℕ) :
    (itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI j).W
        (lpWG O fP MP bP SpP C NP hNP q g G k (j + 1)) =
      lpWG O fP MP bP SpP C NP hNP q g G (k + 1) j := by
  funext r m
  unfold itS
  rw [dif_pos hj]
  show (pexec MP O fP NP hNP (q j) (getDS r) (rd hP r) (view bP SpP m)).bind
      (dkG bP SpP C (fun r' m' => ((lpWG O fP MP bP SpP C NP hNP q g G k (j + 1))
        (Flat.glS (g j) j r' m').1 (Flat.glS (g j) j r' m').2.1).map
          (Machine.appendOut (Flat.glS (g j) j r' m').2.2)) (q j) r m) = _
  simp only [lpWG]
  congr 2
  funext r' m'
  rw [glK_eq]
include hInP hInX hlen hn hst hgl hw hC hI in
theorem loop_chainW (G : Cont w) : ∀ i k, i + k = n →
    (PhS.chain (LI InP) (itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI)
        i).W (lpWG O fP MP bP SpP C NP hNP q g G k i) =
      lpWG O fP MP bP SpP C NP hNP q g G (i + k) 0 := by
  intro i
  induction i with
  | zero => intro k _; rw [Nat.zero_add]; rfl
  | succ i ih =>
    intro k hik
    show (PhS.chain (LI InP) _ i).W ((itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl
      hw hC hI i).W (lpWG O fP MP bP SpP C NP hNP q g G k (i + 1))) = _
    rw [itS_W bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI i (by omega) G k,
      ih (k + 1) (by omega)]
    congr 1; omega
end loop
section circ
open PerfORAM.EmbedR
theorem apply_frame {W : Type} (g : OblivCircuit.Gate W) (S : ℕ → Prop) (hS : ∀ i, ¬ S (g.addr i))
    (ρ : Fin g.m) (m m' : ℕ → W) (h : ∀ a, ¬ S a → m a = m' a) :
    (∀ a, ¬ S a → g.apply m ρ a = g.apply m' ρ a) ∧ ∀ a, S a → g.apply m ρ a = m a := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold OblivCircuit.Gate.apply
    by_cases hex : ∃ i, g.addr i = a
    · simp only [dif_pos hex]
      have e : (fun i => m (g.addr i)) = fun i => m' (g.addr i) := funext fun i => h _ (hS i)
      rw [e]
    · simp only [dif_neg hex]; exact h a ha
  · unfold OblivCircuit.Gate.apply
    have hex : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => hS i (hi ▸ ha)
    simp only [dif_neg hex]
theorem run_frame {W : Type} (S : ℕ → Prop) : ∀ (c : OblivCircuit.Circuit W), (∀ g ∈ c, ∀ i, ¬ S (g.addr i)) →
    ∀ (t : OblivCircuit.Circuit.Tape c) (m m' : ℕ → W), (∀ a, ¬ S a → m a = m' a) →
      (∀ a, ¬ S a → OblivCircuit.Circuit.run c t m a = OblivCircuit.Circuit.run c t m' a) ∧
        ∀ a, S a → OblivCircuit.Circuit.run c t m a = m a
  | [], _, _, _, _, h => ⟨h, fun _ _ => rfl⟩
  | g :: c, hc, t, m, m', h => by
    have hg := apply_frame g S (hc g (by simp)) t.1 m m' h
    have ih := run_frame S c (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')) t.2 _ _ hg.1
    refine ⟨ih.1, fun a ha => ?_⟩
    show OblivCircuit.Circuit.run c t.2 (g.apply m t.1) a = m a
    rw [ih.2 a ha, hg.2 a ha]
theorem run_ovl (bP SpP sbP : ℕ) (c : Circ w) (hc : ∀ g ∈ c, ∀ i, ¬ PS bP SpP sbP (g.addr i))
    (t : OblivCircuit.Circuit.Tape c) (rP : Regs w 960) (mh mP : Mem w) :
    OblivCircuit.Circuit.run c t (ovl sbP rP (merge bP SpP mh mP)) =
      ovl sbP rP (merge bP SpP (OblivCircuit.Circuit.run c t mh) mP) := by
  have hfr := run_frame (PS bP SpP sbP) c hc t (ovl sbP rP (merge bP SpP mh mP)) mh (fun a ha => by
    unfold PS at ha; simp only [ovl, merge]; rw [dif_neg (by omega), if_neg (by omega)])
  funext a
  by_cases ha : PS bP SpP sbP a
  · rw [hfr.2 a ha]
    unfold PS at ha
    simp only [ovl, merge]
    split_ifs <;> first | rfl | omega
  · rw [hfr.1 a ha]
    unfold PS at ha
    simp only [ovl, merge]; rw [dif_neg (by omega), if_neg (by omega)]
theorem hiEq_setIdx {r r' : Regs w 1021} (h : PForm.HiEq r r') (k : ℕ) :
    PForm.HiEq (setIdx r k) (setIdx r' k) := by
  intro i hi
  simp only [setIdx, Function.update_apply]
  split_ifs
  · rfl
  · rfl
  · exact h i hi
end circ
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.Access Headline.Rebuild
variable {w : ℕ}
theorem hi_prep (k : ℕ) {r r' : Regs w 1021} (h : PForm.HiEq r r') :
    PForm.HiEq (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1))
      (setPh (CPhase.cpre (setLx (zW r' 990) 990)) (k + 1)) := by
  intro i hi
  simp only [setPh, CPhase.cpre, PerfORAM.EmbedR.setIdx, setLx, zW, ldW, Function.update_apply]
  split_ifs <;> first | rfl | exact h i hi
theorem r0_zW {r r' : Regs w 1021} (h : PForm.HiEq r r') :
    R0 (setLx (zW r 990) 990) (setLx (zW r' 990) 990) := by
  intro i hi
  simp only [setLx, zW, ldW, Function.update_apply]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact h i (by omega)
theorem bnx_hi (x x' : Regs w 1021) (h : R0 x x') : bnx x = bnx x' := by
  simp only [bnx]; rw [setIn_R0 (K := 1021) h]
section rpf
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem inL_hi (k c : ℕ) (r r' : Regs w 1021) (h : PForm.HiEq r r') (hq : InL k c r) : InL k c r' := by
  obtain ⟨e1, -, -, -, -, e6, -⟩ := hiR h c
  exact ⟨e1 ▸ hq.1, e6.1 hq.2⟩
theorem qi_LE (md : Md) (n k c : ℕ) : QI a.baseP a.SpP a.sbP md (LoopEnd n (InL (w := w) k c)) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h c
    exact ⟨inL_hi k c r r' h hq.1, e2 ▸ hq.2.1, e4 ▸ hq.2.2.1, e5 ▸ hq.2.2.2⟩
theorem qi_CE (md : Md) (k : ℕ) (cc : PerfORAM.EmbedR.Circ w) (c : ℕ) :
    QI a.baseP a.SpP a.sbP md (CE k cc c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, -, -, -, -, e6, e7⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e6.1 hq.2.1, e7 ▸ hq.2.2⟩
end rpf
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section defs
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  {N : Machine w 1021} {O : Oracle w}
variable {bP SpP sbP MP fP NP hNP} in
noncomputable def PFormD.cnt_eq {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {mi mo : Md}
    {n n' : ℕ} (h : PFormD bP SpP sbP MP fP NP hNP S mi mo n) (e : n = n') :
    PFormD bP SpP sbP MP fP NP hNP S mi mo n' :=
  ⟨h.V, h.ν, h.prog, by subst e; exact h.spec⟩
end defs
section ccall
open Headline.CCall
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
variable (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r')
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
  (hlay : ∀ x, ((sb ≤ x ∧ x < sb + 990) ∨ (c.base ≤ x ∧ x < c.base + c.Sp)) →
    (x < bP ∨ bP + SpP ≤ x) ∧ (x < sbP ∨ sbP + 960 ≤ x))
  (hnxt : ∀ x x' : Regs w 1021, (∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) → nxt x = nxt x')
include hsel hdep hC hw hx hL hselL hret hS hQ hlay hnxt in
noncomputable def PFormD.ccall :
    PFormD bP SpP sbP MP fP NP hNP (PhS.ccall N sel hsel hdep O Pc Qc c hC hw sb f nxt nxt2 hx hL hselL hret
      hS hQ) .spl .spl 0 := by
  refine ⟨Fin f → Tape.Coin c.M, PMF.uniformOfFintype _,
    fun t => [PIns.up (ccU O c sb f nxt nxt2 t)], fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; rfl
  · intro rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h hx'
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, h3, -⟩ := h
    subst rP' mP'
    refine ⟨?_, hz⟩
    simp only [ccU, Option.bind_some] at hx'
    unfold ccD at hx'
    split at hx'
    · simp at hx'
    · rename_i ri mi ti _
      split_ifs at hx' with hg
      swap
      · simp at hx'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
      obtain ⟨rfl, -, -⟩ := hx'
      show Qc (nxt2 _)
      rw [← rL_spl bP SpP sbP c sb nxt hlay hnxt hJ.1 hJ.2]
      exact hQ r m hr ri ti.length
  · intro G hG rh mh rP mP r m t0 y hr hJ hz
    show (ccWG O c sb nxt2 G (nxt (setLx (ldW sb r m 990) 990)) m f).map (appendOut t0) = _
    rw [rL_spl bP SpP sbP c sb nxt hlay hnxt hJ.1 hJ.2]
    unfold ccWG
    rw [Tape.run_tape, view_spl bP SpP sbP c sb hlay hJ.2, PMF.bind_map, PMF.map_bind]
    congr 1; funext t
    rw [qexec_up1, PMF.pure_bind]
    simp only [Function.comp, ccU, Option.bind_some]
    unfold ccD
    split
    · rename_i hd
      rw [hd]; simp only [Option.map_none]; exact PMF.pure_map _ _
    · rename_i ri mi ti hd
      rw [hd]
      dsimp only
      split_ifs with hg
      · simp only [Option.map_some, kern, inst]
        rw [PMF.map_comp, appendOut_appendOut, mem_after_spl bP SpP sbP c sb hlay hJ.2]
      · exact PMF.pure_map _ _
end ccall
end Headline.PForm
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section sat
open Headline.Access
noncomputable def pfD_sLk (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP c : ℕ) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) (e : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLk a O hw fP c hCP hlL hIL) (.win e) (.win 0)
      (Dict.cnt (a.pL c)) :=
  PFormD.dop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis (a.CP c) (a.pL c) (InD 1 c) (inD_stab 1 c) _
    (one_le_w hw) hlL hCP hIL e
    (qi_hi _ _ _ _ _ fun r r' h hq => inD_hi 1 c _ r r' h hq)
noncomputable def pfD_sCall (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (c j : ℕ)
    (hC : a.cC j < 2 ^ w * 2 ^ w) (hj : j + 1 < 2 ^ w)
    (hlay : ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
      (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCall a O hw fC c j hC hj) .spl .spl 0 :=
  PFormD.ccall a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (oramM a) O (sel a) (sel_spec a) (sel_dep a) _ _
    (cLev a c j) hC hw (a.csb j) (fC j) ldU svU _ _ _ _ _ _ hlay ldU_hi
end sat
section spill
open Headline.CCall
noncomputable def pfD_sSp (a : Access.APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP c : ℕ)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) (e : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (Access.sSp a O hw c) (.win e) .spl 0 := by
  refine PFormD.det a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (.win e) .spl 991 _ _ _
    (qi_hi _ _ _ _ _ fun r r' h hq => ?_) fun rh mh rP mP r m _ hJ _ =>
      ⟨jr_spill a.baseP a.SpP a.sbP hdis e Access.spU (fun r r' h i hi => ?_) hJ, rfl⟩
  · have d := disp_hiEq h
    exact ⟨d.ph.symm.trans hq.1, by unfold lxOf; rw [← h lxR (by decide)]; exact hq.2.1,
      d.lv.symm.trans hq.2.2.1, ⟨fun hd => hq.2.2.2.1 (d.dead.2 hd), d.ctr.symm.trans hq.2.2.2.2⟩⟩
  · simp only [Access.spU, Access.saveG, CCall.setPh, setLx, Function.update_apply]
    split_ifs <;> first | rfl | exact h _ (by decide) | exact h i hi
noncomputable def pfD_sRl (a : Access.APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP c : ℕ)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (Access.sRl a O hw c) .spl (.win 0) 0 := by
  refine PFormD.det a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP .spl (.win 0) 991 _ _ _
    (qi_hi _ _ _ _ _ fun r r' h hq => inD_hi 8 c 0 r r' h hq) fun rh mh rP mP r m _ hJ _ =>
      ⟨jr_reload a.baseP a.SpP a.sbP hdis Access.riU (fun r r' h i hi => ?_)
        (fun r i hi => Frame.riU_lo r i hi) hJ, rfl⟩
  have hD : getDS r = getDS r' := getDS_hi h
  have hn : Access.neOf r = Access.neOf r' := by
    simp only [Access.neOf, h Access.adR (by decide), h Access.opR (by decide), h Access.daR (by decide),
      h Access.anR (by decide)]
  simp only [Access.riU, setPc, setMd, CCall.setPh, Function.update_apply]
  split_ifs
  · rfl
  · rfl
  · rfl
  · simp only [setDS, hD, hn]
    split_ifs
    · rfl
    · simp only [Access.restoreG, Function.update_apply]
      split_ifs
      · exact h _ (by decide)
      · exact h _ (by decide)
      · exact h i hi
end spill
section mid
open Headline.Access Headline.CCall
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hlay in
noncomputable def pfD_sLev (j : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLev a O hw fC hLw hcC c j) .spl .spl 0 := by
  delta sLev
  exact PFormD.dite
    (fun hj => PFormD.dite
      (fun hf => PFormD.comp _ _ _ _ _ _ _
        (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P4 a c _ j) (lvU_hu a) (lvU_lo a))
        (pfD_sCall a O hw fP fC c j _ _ (hlay j hj)) (qi_P4 a c _ j))
      (fun _ => PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_I3 a c _ (j + 1)) (lvU_hu a) (lvU_lo a)))
    (fun _ => PFormD.bot _ _ _ _ _ _ _ _ _)
include hlay in
noncomputable def pfD_sLoop : PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLoop a O hw fC hLw hcC c) .spl .spl 0 :=
  PFormD.comp _ _ _ _ _ _ _
    (PFormD.chain _ _ _ _ _ _ _ (I3 c) (sLev a O hw fC hLw hcC c) .spl (qi_I3 a c _)
      (pfD_sLev a O hw fP fC hLw hcC c hlay) a.L)
    (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P7 a c _) (lvU_hu a) (lvU_lo a)) (qi_I3 a c _ a.L)
noncomputable def PFormD.skip3 {N : Machine w 1021} {P Q : Regs w 1021 → Prop} (u : Regs w 1021 → Regs w 1021)
    (hst : ∀ r, P r → N.step r = skipOp (u r)) (hQ : ∀ r, P r → Q (u r))
    (hQI : QI a.baseP a.SpP a.sbP (.win 3) Q)
    (hu : ∀ r r', HiEq r r' → (∀ i : Fin (1021 + 3), i.val < 3 → r i = r' i) → HiEq (u r) (u r'))
    (hlo : ∀ r (i : Fin (1021 + 3)), i.val < 963 → u r i = r i) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (PhS.skip N O P Q u hst hQ) (.win 3) (.win 3) 0 :=
  PFormD.det _ _ _ _ _ _ _ (.win 3) (.win 3) 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJ _ =>
    ⟨⟨hu _ _ hJ.1 fun i hi => hJ.2.1 i hi hi, fun i h1 h2 => by
      dsimp only; rw [hlo _ i (by omega), hlo _ i (by omega)]; exact hJ.2.1 i h1 h2,
      fun i h => by dsimp only; rw [hlo _ i h.2]; exact hJ.2.2.1 i h, hJ.2.2.2⟩, rfl⟩
include hdis in
noncomputable def pfD_sIn (hCP : a.CP c < 2 ^ w * 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sIn a O hw fP c hCP hlI hII) (.win 0) (.win 0)
      (Dict.cnt (a.pI c)) :=
  PFormD.dop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis (a.CP c) (a.pI c) (InD 8 c) (inD_stab 8 c) _
    (one_le_w hw) hlI hCP hII 0 (qi_D a _ 8 c _)
include hdis hlay in
noncomputable def pfD_accS (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII)
      (.win 3) (.win 0) (Dict.cnt (a.pL c) + Dict.cnt (a.pI c)) := by
  have h : PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP
      (accS a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII) (.win 3) (.win 0)
      (0 + (Dict.cnt (a.pL c) + (0 + (0 + (0 + (0 + (Dict.cnt (a.pI c) + 0))))))) := PFormD.comp _ _ _ _ _ _ _
    (PFormD.skip3 a O fP entU _ _ (qi_D a _ 1 c 0) entU_hu entU_lo)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sLk a O hw fP c hCP hlL hIL hdis 3)
      (PFormD.comp _ _ _ _ _ _ _
        (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P2 a c _) lkU_hu (fun r i hi => Frame.lkU_lo r i (by omega)))
        (PFormD.comp _ _ _ _ _ _ _ (pfD_sSp a O hw fP c hdis 0)
          (PFormD.comp _ _ _ _ _ _ _ (pfD_sLoop a O hw fP fC hLw hcC c hlay)
            (PFormD.comp _ _ _ _ _ _ _ (pfD_sRl a O hw fP c hdis)
              (PFormD.comp _ _ _ _ _ _ _ (pfD_sIn a O hw fP c hdis hCP hlI hII)
                (PFormD.skip _ _ _ _ _ _ _ _ _ _ _ (qi_P9 a _ (c + 1)) finU_hu finU_lo)
                (qi_D a _ 8 c _))
              (qi_D a _ 8 c 0))
            (qi_P7 a c _))
          (qi_I3 a c _ 0))
        (qi_P2 a c _))
      (qi_D a _ 1 c _))
    (qi_D a _ 1 c 0)
  exact PFormD.cnt_eq h (by simp only [Nat.zero_add, Nat.add_zero])
end mid
end Headline.PForm
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw
variable {w : ℕ}
section obs
variable (bP SpP sbP : ℕ)
variable (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021} {O : Oracle w}
abbrev PFormOE {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) (mi mo : Md) (n : ℕ) (V : Type) (ν : PMF V)
    (prog : V → List (PIns (CS w) w)) : Prop :=
  (∀ v, cntQ (prog v) = n) ∧
    (∀ v y rP mP x' rP' mP' hs,
      some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (none, y) rP mP).support → x'.1 = none) ∧
    (∀ rh mh rP mP r m t0 y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
      ∀ v x' rP' mP' hs rh' mh' t',
        some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (some (rh, mh, t0), y) rP mP).support →
        x'.1 = some (rh', mh', t') → Q (inst bP SpP sbP mo rh' mh' rP' mP').1 ∧ HZ SpP mP') ∧
    ∀ (β : Type) (F : Option (Regs w 1021 × Mem w × Trace) → PMF (Option β)), OInv bP SpP sbP mo Q F →
      ∀ rh mh rP mP r m y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
        (S.W stopC r m).bind F =
          ν.bind fun v => (qexec MP O fP NP hNP (prog v) (some (rh, mh, []), y) rP mP).bind
            (kernF bP SpP sbP mo F)
structure PFormOD {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) (mi mo : Md) (n : ℕ) : Type 1 where
  V : Type
  ν : PMF V
  prog : V → List (PIns (CS w) w)
  spec : PFormOE bP SpP sbP MP fP NP hNP S mi mo n V ν prog
noncomputable def PFormD.obs {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {e e' n : ℕ}
    (hpf : PFormD bP SpP sbP MP fP NP hNP S (.win e) (.win e') n) (hL : Lin S) :
    PFormOD bP SpP sbP MP fP NP hNP S (.win e) (.win e') n := by
  refine ⟨hpf.V, hpf.ν, hpf.prog, ?_⟩
  obtain ⟨V, ν, prog, hc, hd, hu, hW⟩ := hpf
  dsimp only
  refine ⟨hc, hd, hu, fun β F hF rh mh rP mP r m y hr hJ hz => ?_⟩
  obtain ⟨L, hLq, hLs, hLW⟩ := lin_stop hL r m hr
  rw [hLs]
  have hk : L.map (kapO sbP e') = ν.bind fun v => (qexec MP O fP NP hNP (prog v) (some (rh, mh, []), y)
      rP mP).bind (kern bP SpP sbP (.win e') (kapC sbP e')) := by
    have h1 := hW (kapC sbP e') (kapC_jins bP SpP sbP e' Q) rh mh rP mP r m [] y hr hJ hz
    rw [appendOut_nil, PMF.map_id, hLW] at h1
    rw [← h1, PMF.map]
    congr 1; funext o; exact (bindOut_kapC sbP e' o).symm
  have hkern : ∀ v, ∀ o ∈ (qexec MP O fP NP hNP (prog v) (some (rh, mh, []), y) rP mP).support,
      (kern bP SpP sbP (.win e') (kapC sbP e') o).bind F = kernF bP SpP sbP (.win e') F o := by
    intro v o ho
    rcases o with _ | ⟨⟨_ | ⟨rh', mh', t'⟩, y'⟩, rP', mP', hs⟩
    · simp only [kern, kernF, PMF.pure_bind]; exact hF.1
    · simp only [kern, kernF, PMF.pure_bind]; exact hF.1
    · obtain ⟨q1, z1⟩ := hu rh mh rP mP r m [] y hr hJ hz v _ rP' mP' hs rh' mh' t' ho rfl
      simp only [kern, kernF, kapC, PMF.pure_map, PMF.pure_bind, Machine.appendOut, Option.map_some,
        List.append_nil]
      have hj := jr_inst bP SpP sbP (.win e') rh' mh' rP' mP'
      exact hF.2 rh' mh' rP' mP' _ _ t' ((jr_kap bP SpP sbP e').1 hj) z1 q1
  have hfac : L.bind F = L.bind (F ∘ kapO sbP e') := by
    refine bind_congr_supp' _ _ _ fun o ho => ?_
    rcases o with _ | ⟨r', m', t⟩
    · rfl
    have hm : kapO sbP e' (some (r', m', t)) ∈ (L.map (kapO sbP e')).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨_, ho, rfl⟩
    rw [hk, PMF.mem_support_bind_iff] at hm
    obtain ⟨v, -, hm⟩ := hm
    rw [PMF.mem_support_bind_iff] at hm
    obtain ⟨o2, ho2, hm⟩ := hm
    rcases o2 with _ | ⟨⟨_ | ⟨rh', mh', t'⟩, y'⟩, rP', mP', hs⟩
    · simp [kern, kapO] at hm
    · simp [kern, kapO] at hm
    · obtain ⟨q1, z1⟩ := hu rh mh rP mP r m [] y hr hJ hz v _ rP' mP' hs rh' mh' t' ho2 rfl
      simp only [kern, kapC, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Machine.appendOut,
        Option.map_some, kapO, Option.some.injEq, Prod.mk.injEq, List.append_nil] at hm
      obtain ⟨e1, e2, rfl⟩ := hm
      have hj := jr_inst bP SpP sbP (.win e') rh' mh' rP' mP'
      have hk' := (jr_kap bP SpP sbP e').1 hj
      rw [← e1, ← e2] at hk'
      have hj' := (jr_kap bP SpP sbP e').2 hk'
      simp only [Function.comp, kapO, Option.map_some]
      rw [hF.2 rh' mh' rP' mP' _ _ t hj' z1 q1, hF.2 rh' mh' rP' mP' _ _ t hk' z1 q1]
  rw [hfac, ← PMF.bind_map, hk, PMF.bind_bind]
  congr 1; funext v
  rw [PMF.bind_bind]
  exact bind_congr_supp' _ _ _ (hkern v)
end obs
section fin
open Headline.Access
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
noncomputable def pfD_sNo (c : ℕ) (hdue : a.due c = false) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sNo a O hw c hdue) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) (dueU a) _ _ (qi_P11 a _ c) (dueU_hu a) (dueU_lo a)
noncomputable def PFormD.skipM {N : Machine w 1021} {P Q : Regs w 1021 → Prop} (mi mo : Md)
    (u : Regs w 1021 → Regs w 1021) (hst : ∀ r, P r → N.step r = skipOp (u r)) (hQ : ∀ r, P r → Q (u r))
    (hQI : QI a.baseP a.SpP a.sbP mo Q)
    (hJ : ∀ rh mh rP mP r m, JR a.baseP a.SpP a.sbP mi rh mh rP mP r m →
      JR a.baseP a.SpP a.sbP mo (u rh) mh rP mP (u r) m) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (Access.PhS.skip N O P Q u hst hQ) mi mo 0 :=
  PFormD.det _ _ _ _ _ _ _ mi mo 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJr _ => ⟨hJ _ _ _ _ _ _ hJr, rfl⟩
noncomputable def pfD_sAns (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sAns a O hw c) (.win 0) (.win 2) 0 :=
  PFormD.skipM a O fP (.win 0) (.win 2) ansU _ _ (qi_halted a c) fun _ _ _ _ _ _ hJ => jr_ans a hJ
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hdis hlay in
noncomputable def pfD_accF (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
    (hdue : a.due (c + 1) = false) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accF a O hw fP fC hLw hcC c hc hCP hlL hlI hIL hII hdue)
      (.win 3) (.win 2) (Dict.cnt (a.pL c) + Dict.cnt (a.pI c)) := by
  have h := PFormD.comp _ _ _ _ _ _ _ (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sNo a O hw fP (c + 1) hdue) (pfD_sAns a O hw fP (c + 1)) (qi_P11 a _ _))
    (qi_P9 a _ (c + 1))
  exact PFormD.cnt_eq h (by simp only [Nat.add_zero])
end fin
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.DispC
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Access Headline.CCall
variable {w : ℕ} {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
structure StV (r : Regs w 1021) : Prop where
  f1 : flagK r 1 ↔ (findKey S₁ (r adR)).isSome = true
  f2 : flagK r 2 ↔ (findKey S₁ (r adR)).isSome = false ∧ (findKey S₂ (r adR)).isSome = true
  v1 : flagK r 1 → findKey S₁ (r adR) = some (r rvR)
  v2 : flagK r 2 → findKey S₂ (r adR) = some (r rvR)
def qOf (r : Regs w 1021) : Option (Word w) := if (r fdR).val = 1 then none else some (r adR)
def ansOf (r : Regs w 1021) : Option (Word w) := if (r fdR).val = 1 then some (r anR) else none
theorem val_one (hw : 1 < 2 ^ w) : (Word.ofNat w 1).val = 1 := by
  simp only [Word.ofNat, Fin.val_mk]; exact Nat.mod_eq_of_lt hw
theorem ansL_eq (hw : 1 < 2 ^ w) (r : Regs w 1021) (hf : (r fdR).val ≠ 1) (H : StV S₁ S₂ r) :
    ansOf (ansL r) = combAnswer S₁ S₂ (some (r adR)) (answer r) := by
  have hne : fdR ≠ (anR : Fin (1021 + 3)) := by decide
  have u1 : ∀ x : Word w, ansOf (Function.update (Function.update r fdR (Word.ofNat w 1)) anR x) =
      some x := fun x => by
    simp only [ansOf, Function.update_apply, if_neg hne, if_true, val_one hw]
  unfold ansL
  rw [if_neg hf]
  simp only [combAnswer]
  by_cases h1 : flagK r 1
  · rw [if_pos (Or.inl h1), u1, H.v1 h1]
  · have n1 : findKey S₁ (r adR) = none := by
      cases e : findKey S₁ (r adR)
      · rfl
      · exact absurd (H.f1.2 (by rw [e]; rfl)) h1
    by_cases h2 : flagK r 2
    · rw [if_pos (Or.inr h2), u1, n1, H.v2 h2]
    · have n2 : findKey S₂ (r adR) = none := by
        cases e : findKey S₂ (r adR)
        · rfl
        · exact absurd (H.f2.2 ⟨by rw [n1]; rfl, by rw [e]; rfl⟩) h2
      rw [if_neg (by tauto), n1, n2]
      simp only [answer]
      by_cases h0 : r 0 = Word.ofNat w 1
      · rw [if_pos h0, if_pos h0, u1]
      · rw [if_neg h0, if_neg h0]
        simp only [ansOf, if_neg hf]
end Headline.DispC
end
section
set_option autoImplicit false
namespace Headline.DView
open OblivRAM OblivRAMLib OblivRAMLib.Machine OblivHT OblivHT2 CombX.Wrap CombX.CallGe Headline.Regmap Headline.GCall Headline.Dict Headline.CCall Headline.Seg Headline.Access Headline.Frame Headline.DispC Headline.DOp Headline.DOpP
variable {w : ℕ}
theorem mem_tgE {m : ℕ} (t : ℕ) (S : Fin m → Elem w) (e : Ent w) :
    e ∈ tgE t S ↔ ∃ p k v, S p = some (k, v) ∧ e = tagE t k v := by
  simp only [tgE, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : S p with
    | none => rw [h] at hp; cases hp
    | some kv => rw [h] at hp; cases hp; exact ⟨p, kv.1, kv.2, h, rfl⟩
  · rintro ⟨p, k, v, h, rfl⟩; exact ⟨p, by rw [h]; rfl⟩
theorem val_ofNat {t : ℕ} (h : t < 2 ^ w) : (Word.ofNat w t).val = t := by
  simp only [Word.ofNat]; exact Nat.mod_eq_of_lt h
theorem stampE_0 (e : Ent w) : stampE e 0 = e 0 := by unfold stampE; split_ifs <;> rfl
theorem key_stampE (e : Ent w) : key (stampE e) = key e := by unfold key; rw [stampE_0]
theorem stampE_1 {e : Ent w} (h : (e 1).val + 4 < 2 ^ w) :
    (stampE e 1).val = if (e 1).val / 4 % 2 = 1 then (e 1).val else (e 1).val + 4 := by
  unfold stampE
  split_ifs with hb
  · rfl
  · exact val_ofNat h
theorem stampE_idem {e : Ent w} (h : (e 1).val + 4 < 2 ^ w) : stampE (stampE e) = stampE e := by
  by_cases hb : (e 1).val / 4 % 2 = 1
  · have e1 : stampE e = e := by unfold stampE; rw [if_pos hb]
    rw [e1, e1]
  · have h1 := stampE_1 h
    rw [if_neg hb] at h1
    have hb' : (stampE e 1).val / 4 % 2 = 1 := by rw [h1]; omega
    rw [stampE.eq_1 (stampE e), if_pos hb']
theorem key_mkS (s : ℕ → Bool) (e : Ent w) : key (mkS s e) = key e := by
  unfold mkS; split_ifs
  · exact key_stampE e
  · rfl
theorem mkS_tagE (s : ℕ → Bool) {t : ℕ} (k v : Word w) (ht : t / 4 % 2 = 0) (h4 : t + 4 < 2 ^ w) :
    mkS s (tagE t k v) = tagE (t + 4 * (s k.val).toNat) k v := by
  unfold mkS
  have hk : key (tagE t k v) = k.val := rfl
  rw [hk]
  cases hs : s k.val
  · simp
  · simp only [if_true, Bool.toNat_true]
    unfold stampE
    have h1 : ((tagE t k v) 1).val = t := val_ofNat (by omega)
    rw [h1, if_neg (by omega)]
    rfl
theorem lvM_false {m₁ m₂ : ℕ} (i : ℕ) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    lvM i (fun _ => false) S₁ S₂ = lvE i S₁ S₂ := by
  have e : mkS (w := w) (fun _ => false) = id := by funext e; simp [mkS]
  unfold lvM; rw [e, List.map_id]
theorem mem_lvM {m₁ m₂ : ℕ} {i : ℕ} (hi : 8 * i + 8 ≤ 2 ^ w) (s : ℕ → Bool) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) (e : Ent w) :
    e ∈ lvM i s S₁ S₂ ↔
      (∃ p k v, S₁ p = some (k, v) ∧ e = tagE (8 * i + 1 + 4 * (s k.val).toNat) k v) ∨
      (∃ p k v, S₂ p = some (k, v) ∧ e = tagE (8 * i + 2 + 4 * (s k.val).toNat) k v) := by
  unfold lvM
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases List.mem_append.1 hx with h1 | h2
    · obtain ⟨p, k, v, hp, rfl⟩ := (mem_tgE _ _ _).1 h1
      exact Or.inl ⟨p, k, v, hp, mkS_tagE s k v (by omega) (by omega)⟩
    · obtain ⟨p, k, v, hp, rfl⟩ := (mem_tgE _ _ _).1 h2
      exact Or.inr ⟨p, k, v, hp, mkS_tagE s k v (by omega) (by omega)⟩
  · rintro (⟨p, k, v, hp, rfl⟩ | ⟨p, k, v, hp, rfl⟩)
    · exact ⟨tagE (8 * i + 1) k v, List.mem_append_left _ ((mem_tgE _ _ _).2 ⟨p, k, v, hp, rfl⟩),
        mkS_tagE s k v (by omega) (by omega)⟩
    · exact ⟨tagE (8 * i + 2) k v, List.mem_append_right _ ((mem_tgE _ _ _).2 ⟨p, k, v, hp, rfl⟩),
        mkS_tagE s k v (by omega) (by omega)⟩
def KeyFun {m : ℕ} (S : Fin m → Elem w) : Prop :=
  ∀ p q (k v v' : Word w), S p = some (k, v) → S q = some (k, v') → v = v'
theorem findKey_isSome {m : ℕ} (S : Fin m → Elem w) (k : Word w) :
    (findKey S k).isSome = true ↔ ∃ p v, S p = some (k, v) := by
  unfold findKey
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]; exact h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact h
theorem findKey_of {m : ℕ} {S : Fin m → Elem w} (hS : KeyFun S) {p : Fin m} {k v : Word w}
    (h : S p = some (k, v)) : findKey S k = some v := by
  unfold findKey
  have hx : ∃ i v, S i = some (k, v) := ⟨p, v, h⟩
  rw [dif_pos hx]
  have h2 := Classical.choose_spec (Classical.choose_spec hx)
  rw [hS _ _ _ _ _ h2 h]
section inv
variable {m₁ m₂ : ℕ} (L : ℕ) (live : ℕ → Bool) (St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w))
def DVInv (V : List (Ent w)) : Prop :=
  ∃ F B, ∃ σ : ℕ → ℕ → Bool, V = F ++ B ∧ (∀ e ∈ F, tagSt (e 1) = 0) ∧ BOk L live St σ B
end inv
theorem tagLev_of {t : Word w} {i k : ℕ} (h : t.val = 8 * i + k) (hk : k < 8) : tagLev t = i := by
  unfold tagLev; rw [h]; omega
theorem ls_tag {m₁ m₂ : ℕ} {L : ℕ} {live : ℕ → Bool}
    {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)} {σ : ℕ → ℕ → Bool} (hL : 8 * L ≤ 2 ^ w)
    {e : Ent w} (h : LS L live St σ e) :
    ∃ i < L, live i = true ∧ tagLev (e 1) = i ∧ (e 1).val < 8 * L ∧
      ((tagSt (e 1) = 1 ∧ (e 1).val = 8 * i + 1 + 4 * (σ i (key e)).toNat ∧
          ∃ p, (St i).1 p = some (e 0, e 2)) ∨
        (tagSt (e 1) = 2 ∧ (e 1).val = 8 * i + 2 + 4 * (σ i (key e)).toNat ∧
          ∃ p, (St i).2 p = some (e 0, e 2))) := by
  obtain ⟨i, hi, hl, he⟩ := h
  refine ⟨i, hi, hl, ?_⟩
  rcases (mem_lvM (by omega) _ _ _ e).1 he with ⟨p, k, v, hp, rfl⟩ | ⟨p, k, v, hp, rfl⟩
  · have hb := Bool.toNat_le (σ i k.val)
    have hv : (tagE (8 * i + 1 + 4 * (σ i k.val).toNat) k v 1).val = 8 * i + 1 + 4 * (σ i k.val).toNat :=
      val_ofNat (by omega)
    refine ⟨?_, by rw [hv]; omega, Or.inl ⟨?_, by rw [hv]; rfl, p, hp⟩⟩
    · unfold tagLev; rw [hv]; omega
    · unfold tagSt; rw [hv]; omega
  · have hb := Bool.toNat_le (σ i k.val)
    have hv : (tagE (8 * i + 2 + 4 * (σ i k.val).toNat) k v 1).val = 8 * i + 2 + 4 * (σ i k.val).toNat :=
      val_ofNat (by omega)
    refine ⟨?_, by rw [hv]; omega, Or.inr ⟨?_, by rw [hv]; rfl, p, hp⟩⟩
    · unfold tagLev; rw [hv]; omega
    · unfold tagSt; rw [hv]; omega
theorem find_B {F B : List (Ent w)} (hF : ∀ e ∈ F, tagSt (e 1) = 0) {k : ℕ} {e : Ent w}
    (h : (F ++ B).find? (fk k) = some e) (he : tagSt (e 1) ≠ 0) : B.find? (fk k) = some e := by
  rw [List.find?_append] at h
  cases hf : F.find? (fk k) with
  | none => rw [hf] at h; simpa using h
  | some e' =>
    rw [hf] at h
    simp only [Option.some_or] at h
    cases h
    exact absurd (hF _ (List.mem_of_find?_eq_some hf)) he
theorem key_of_find {l : List (Ent w)} {k : ℕ} {e : Ent w} (h : l.find? (fk k) = some e) :
    key e = k := by
  have := List.find?_some h
  simpa [fk] using this
theorem find_isSome_of_mem {l : List (Ent w)} {k : ℕ} {e : Ent w} (he : e ∈ l) (hk : key e = k) :
    ∃ e', l.find? (fk k) = some e' := by
  cases h : l.find? (fk k) with
  | some e' => exact ⟨e', rfl⟩
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp [fk, hk]) (h e he)
structure LInv (V : List (Ent w)) (r : Regs w 1021) : Prop where
  rnone : V.find? (fk (r adR).val) = none → (r rhR).val ≠ 1
  rsome : ∀ e, V.find? (fk (r adR).val) = some e → (r rhR).val = 1 ∧ r rtR = e 1 ∧ r rvR = e 2
  nf : (r fdR).val ≠ 1 → r anR = Word.zero w ∧
    ∀ e, V.find? (fk (r adR).val) = some e → tagSt (e 1) ≠ 0 ∧ lvOf r ≤ tagLev (e 1)
  kb : (r adR).val < 2 ^ w - 1
structure StF {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (r : Regs w 1021) :
    Prop where
  f1 : flagK r 1 ↔ (findKey S₁ (r adR)).isSome = true
  f2 : flagK r 2 ↔ (findKey S₁ (r adR)).isSome = false ∧ (findKey S₂ (r adR)).isSome = true
section main
variable {m₁ m₂ : ℕ} {L : ℕ} {live : ℕ → Bool} {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)}
  {V : List (Ent w)} {r : Regs w 1021}
theorem res_live (hL : 8 * L ≤ 2 ^ w) (hD : DVInv L live St V) (hI : LInv V r)
    (hf : (r fdR).val ≠ 1) (hk : (r adR).val < 2 ^ w - 1) {e : Ent w}
    (he : V.find? (fk (r adR).val) = some e) :
    ∃ σ : ℕ → ℕ → Bool, ∃ j < L, live j = true ∧ lvOf r ≤ j ∧ tagLev (e 1) = j ∧
      ((tagSt (e 1) = 1 ∧ (e 1).val = 8 * j + 1 + 4 * (σ j (r adR).val).toNat ∧
          ∃ p, (St j).1 p = some (r adR, e 2)) ∨
        (tagSt (e 1) = 2 ∧ (e 1).val = 8 * j + 2 + 4 * (σ j (r adR).val).toNat ∧
          ∃ p, (St j).2 p = some (r adR, e 2))) ∧
      ∀ e', LS L live St σ e' → key e' = (r adR).val → (e 1).val ≤ (e' 1).val := by
  obtain ⟨F, B, σ, rfl, hF, hB⟩ := hD
  obtain ⟨hne, hlev⟩ := (hI.nf hf).2 e he
  have hB' := find_B hF he hne
  have hke := key_of_find hB'
  have he0 : e 0 = r adR := Fin.ext hke
  have hls := (hB.memb e (by rw [hke]; exact hk)).1 (List.mem_of_find?_eq_some hB')
  obtain ⟨j, hj, hl, htl, -, ht⟩ := ls_tag hL hls
  rw [he0, hke] at ht
  exact ⟨σ, j, hj, hl, htl ▸ hlev, htl, ht, hB.first _ e hB' hk⟩
theorem ls_slot1 {σ : ℕ → ℕ → Bool} {i : ℕ} (hi : i < L) (hlive : live i = true) {p : Fin m₁} {k v : Word w}
    (h : (St i).1 p = some (k, v)) : LS L live St σ (mkS (σ i) (tagE (8 * i + 1) k v)) :=
  ⟨i, hi, hlive, List.mem_map.2 ⟨_, List.mem_append_left _ ((mem_tgE _ _ _).2 ⟨p, _, _, h, rfl⟩), rfl⟩⟩
theorem ls_slot2 {σ : ℕ → ℕ → Bool} {i : ℕ} (hi : i < L) (hlive : live i = true) {p : Fin m₂} {k v : Word w}
    (h : (St i).2 p = some (k, v)) : LS L live St σ (mkS (σ i) (tagE (8 * i + 2) k v)) :=
  ⟨i, hi, hlive, List.mem_map.2 ⟨_, List.mem_append_right _ ((mem_tgE _ _ _).2 ⟨p, _, _, h, rfl⟩), rfl⟩⟩
theorem tv_slot (hL : 8 * L ≤ 2 ^ w) (σ : ℕ → ℕ → Bool) {i : ℕ} (hi : i < L) (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
    (k v : Word w) :
    ((mkS (σ i) (tagE (8 * i + κ) k v)) 1).val = 8 * i + κ + 4 * (σ i k.val).toNat := by
  rw [mkS_tagE _ _ _ (by omega) (by omega)]
  exact val_ofNat (by have := Bool.toNat_le (σ i k.val); omega)
theorem stF_level (hL : 8 * L ≤ 2 ^ w) (hD : DVInv L live St V) (hI : LInv V r)
    (hi : lvOf r < L) (hlive : live (lvOf r) = true) (hf : (r fdR).val ≠ 1)
    (hk : (r adR).val < 2 ^ w - 1) : StF (St (lvOf r)).1 (St (lvOf r)).2 r := by
  set i := lvOf r with hi_def
  cases hV : V.find? (fk (r adR).val) with
  | none =>
    have hrh := hI.rnone hV
    obtain ⟨F, B, σ, hVe, _, hB⟩ := hD
    have nin : ∀ e, LS L live St σ e → key e = (r adR).val → False := fun e he hke => by
      have := (hB.memb e (by rw [hke]; exact hk)).2 he
      obtain ⟨e', he'⟩ := find_isSome_of_mem (List.mem_append_right F this) hke
      rw [← hVe, hV] at he'; cases he'
    have n1 : (findKey (St i).1 (r adR)).isSome = false := by
      cases h : (findKey (St i).1 (r adR)).isSome
      · rfl
      · obtain ⟨p, v, hp⟩ := (findKey_isSome _ _).1 h
        exact (nin _ (ls_slot1 hi hlive hp) (by rw [key_mkS]; rfl)).elim
    have n2 : (findKey (St i).2 (r adR)).isSome = false := by
      cases h : (findKey (St i).2 (r adR)).isSome
      · rfl
      · obtain ⟨p, v, hp⟩ := (findKey_isSome _ _).1 h
        exact (nin _ (ls_slot2 hi hlive hp) (by rw [key_mkS]; rfl)).elim
    refine ⟨⟨fun h => (hrh h.1).elim, fun h => by rw [n1] at h; cases h⟩,
      ⟨fun h => (hrh h.1).elim, fun h => by rw [n2] at h; cases h.2⟩⟩
  | some e =>
    obtain ⟨hrh, hrt, _⟩ := hI.rsome e hV
    obtain ⟨σ, j, _, _, hij, htl, ht, hmin⟩ := res_live hL hD hI hf hk hV
    have tv1 := tv_slot hL σ hi 1 (Or.inl rfl) (r adR)
    have tv2 := tv_slot hL σ hi 2 (Or.inr rfl) (r adR)
    have hbi := Bool.toNat_le (σ i (r adR).val)
    have hbj := Bool.toNat_le (σ j (r adR).val)
    have hlv : ∀ k, flagK r k ↔ tagLev (e 1) = i ∧ tagSt (e 1) = k := fun k => by
      unfold flagK; rw [hrt]; exact ⟨fun h => h.2, fun h => ⟨hrh, h⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hlv]
      constructor
      · rintro ⟨hl1, hs1⟩
        rcases ht with ⟨_, _, p, hp⟩ | ⟨h1, _⟩
        · have hji : j = i := by rw [← htl, hl1]
          rw [hji] at hp
          exact (findKey_isSome _ _).2 ⟨p, _, hp⟩
        · rw [h1] at hs1; cases hs1
      · intro h
        obtain ⟨p, v, hp⟩ := (findKey_isSome _ _).1 h
        have := hmin _ (ls_slot1 hi hlive hp) (by rw [key_mkS]; rfl)
        rw [tv1 v] at this
        rcases ht with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact ⟨by rw [htl]; omega, h1⟩
        · have hji : j = i := by omega
          rw [hji] at h2; omega
    · rw [hlv]
      constructor
      · rintro ⟨hl1, hs1⟩
        rcases ht with ⟨h1, _⟩ | ⟨_, h2, p, hp⟩
        · rw [h1] at hs1; cases hs1
        · have hji : j = i := by rw [← htl, hl1]
          rw [hji] at hp h2
          refine ⟨?_, (findKey_isSome _ _).2 ⟨p, _, hp⟩⟩
          cases h : (findKey (St i).1 (r adR)).isSome
          · rfl
          · obtain ⟨q, v, hq⟩ := (findKey_isSome _ _).1 h
            have := hmin _ (ls_slot1 hi hlive hq) (by rw [key_mkS]; rfl)
            rw [tv1 v] at this; omega
      · rintro ⟨n1, h2⟩
        obtain ⟨p, v, hp⟩ := (findKey_isSome _ _).1 h2
        have := hmin _ (ls_slot2 hi hlive hp) (by rw [key_mkS]; rfl)
        rw [tv2 v] at this
        rcases ht with ⟨h1, h3, q, hq⟩ | ⟨h1, h3, _⟩
        · have hji : j = i := by omega
          rw [hji] at hq
          rw [(findKey_isSome _ _).2 ⟨q, _, hq⟩] at n1; cases n1
        · exact ⟨by rw [htl]; omega, h1⟩
theorem stV_level (hL : 8 * L ≤ 2 ^ w) (hD : DVInv L live St V) (hI : LInv V r)
    (hi : lvOf r < L) (hlive : live (lvOf r) = true) (hf : (r fdR).val ≠ 1)
    (hk : (r adR).val < 2 ^ w - 1) (hK1 : KeyFun (St (lvOf r)).1) (hK2 : KeyFun (St (lvOf r)).2) :
    StV (St (lvOf r)).1 (St (lvOf r)).2 r := by
  have H := stF_level hL hD hI hi hlive hf hk
  have hval : flagK r 1 ∨ flagK r 2 → ∃ e, V.find? (fk (r adR).val) = some e := fun h => by
    cases hV : V.find? (fk (r adR).val) with
    | some e => exact ⟨e, rfl⟩
    | none => exact absurd (by rcases h with h | h <;> exact h.1) (hI.rnone hV)
  refine ⟨H.f1, H.f2, fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨e, he⟩ := hval (Or.inl h1)
    obtain ⟨hrh, hrt, hrv⟩ := hI.rsome e he
    obtain ⟨σ, j, _, _, hij, htl, ht, _⟩ := res_live hL hD hI hf hk he
    have hs : tagSt (e 1) = 1 := by rw [← hrt]; exact h1.2.2
    have hl : tagLev (e 1) = lvOf r := by rw [← hrt]; exact h1.2.1
    rcases ht with ⟨_, _, p, hp⟩ | ⟨h, _⟩
    · rw [htl] at hl; rw [hl] at hp
      rw [hrv]; exact findKey_of hK1 hp
    · rw [h] at hs; cases hs
  · obtain ⟨e, he⟩ := hval (Or.inr h2)
    obtain ⟨hrh, hrt, hrv⟩ := hI.rsome e he
    obtain ⟨σ, j, _, _, hij, htl, ht, _⟩ := res_live hL hD hI hf hk he
    have hs : tagSt (e 1) = 2 := by rw [← hrt]; exact h2.2.2
    have hl : tagLev (e 1) = lvOf r := by rw [← hrt]; exact h2.2.1
    rcases ht with ⟨h, _⟩ | ⟨_, _, p, hp⟩
    · rw [h] at hs; cases hs
    · rw [htl] at hl; rw [hl] at hp
      rw [hrv]; exact findKey_of hK2 hp
end main
theorem cmdOf_eqF {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (r : Regs w 1021)
    (h : (r fdR).val ≠ 1 → StF S₁ S₂ r) : cmdOf r = lookupCmdX S₁ S₂ (qOf r) := by
  unfold cmdOf qOf
  by_cases hf : (r fdR).val = 1
  · rw [if_pos hf, if_pos hf]; rfl
  · have H := h hf
    rw [if_neg hf, if_neg hf]
    simp only [lookupCmdX]
    by_cases h1 : flagK r 1
    · rw [if_pos h1, if_pos (H.f1.1 h1)]
    · have n1 : (findKey S₁ (r adR)).isSome = false := by
        cases e : (findKey S₁ (r adR)).isSome
        · rfl
        · exact absurd (H.f1.2 e) h1
      rw [if_neg h1, if_neg (show ¬ ((findKey S₁ (r adR)).isSome = true) by rw [n1]; decide)]
      by_cases h2 : flagK r 2
      · rw [if_pos h2, if_pos (H.f2.1 h2).2]
      · have n2 : (findKey S₂ (r adR)).isSome = false := by
          cases e : (findKey S₂ (r adR)).isSome
          · rfl
          · exact absurd (H.f2.2 ⟨n1, e⟩) h2
        rw [if_neg h2, if_neg (show ¬ ((findKey S₂ (r adR)).isSome = true) by rw [n2]; decide)]
def KD (r s : Regs w 1021) : Prop := ∀ i, HD i → s i = r i
theorem kd_trans {r s t : Regs w 1021} (h1 : KD r s) (h2 : KD s t) : KD r t :=
  fun i hi => (h2 i hi).trans (h1 i hi)
theorem kd_upd (r : Regs w 1021) (j : Fin (1021 + 3)) (v : Word w) (hj : ¬ HD j) :
    KD r (Function.update r j v) := fun i hi => by
  rw [Function.update_of_ne]; rintro rfl; exact hj hi
theorem kd_setPh (r : Regs w 1021) (k : ℕ) : KD r (setPh r k) :=
  kd_upd r _ _ (by unfold HD; decide)
theorem kd_setLx (r : Regs w 1021) (k : ℕ) : KD r (setLx r k) :=
  kd_upd r _ _ (by unfold HD; decide)
theorem kd_setLv (r : Regs w 1021) (k : ℕ) : KD r (setLv r k) :=
  kd_upd r _ _ (by unfold HD; decide)
theorem kd_setG (r : Regs w 1021) (k : ℕ) : KD r (setG r k) :=
  kd_trans (kd_upd r _ _ (by unfold HD; decide)) (kd_upd _ _ _ (by unfold HD; decide))
theorem kd_setIn (r : Regs w 1021) (x : Fin 3 → Word w) : KD r (setIn r x) := fun i hi => by
  simp only [setIn]; rw [dif_neg (by have := hi.1; omega)]
theorem kd_ldW (sb : ℕ) (r : Regs w 1021) (m : Mem w) : KD r (ldW sb r m 990) := fun i hi => by
  simp only [ldW]; rw [if_neg (by have := hi.1; omega)]
theorem kd_ext (r : Regs w 1021) (x : Regs w 990) : KD r (ext r x) := fun i hi =>
  ext_hi r x i (by have := hi.1; omega)
theorem kd_lvOf {r s : Regs w 1021} (h : KD r s) : s adR = r adR ∧ s fdR = r fdR ∧ s anR = r anR ∧
    s rhR = r rhR ∧ s rtR = r rtR ∧ s rvR = r rvR :=
  ⟨h _ (by unfold HD; decide), h _ (by unfold HD; decide), h _ (by unfold HD; decide),
    h _ (by unfold HD; decide), h _ (by unfold HD; decide), h _ (by unfold HD; decide)⟩
theorem linv_congr {V : List (Ent w)} {r s : Regs w 1021} (h : KD r s) (hl : lvOf s = lvOf r)
    (hI : LInv V r) : LInv V s := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := kd_lvOf h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a1, a4]; exact hI.rnone
  · rw [a1, a4, a5, a6]; exact hI.rsome
  · rw [a1, a2, a3, hl]; exact hI.nf
  · rw [a1]; exact hI.kb
theorem lkU_regs (r : Regs w 1021) :
    lkU r adR = r adR ∧
    lkU r rhR = Word.ofNat w (if (getDS r).res.isSome then 1 else 0) ∧
    lkU r rtR = ((getDS r).res.getD (fun _ => Word.zero w)) 1 ∧
    lkU r rvR = ((getDS r).res.getD (fun _ => Word.zero w)) 2 ∧
    lkU r fdR = Word.ofNat w (if foundD (getDS r) then 1 else 0) ∧
    lkU r anR = (if foundD (getDS r) then ((getDS r).res.getD (fun _ => Word.zero w)) 2
      else Word.zero w) ∧
    lvOf (lkU r) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [lkU, lvOf, setPh, setLx, setLv, Function.update_apply,
      if_true, if_false] <;> rfl
theorem linv_lkU {V : List (Ent w)} (hw : 1 < 2 ^ w) (r : Regs w 1021)
    (hres : (getDS r).res = V.find? (fk (r adR).val)) (hk : (r adR).val < 2 ^ w - 1) :
    LInv V (lkU r) ∧ lvOf (lkU r) = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lkU_regs r
  refine ⟨⟨fun h => ?_, fun e he => ?_, fun hf => ?_, by rw [a1]; exact hk⟩, a7⟩
  · rw [a1] at h; rw [← hres] at h
    rw [a2, h]; simp [Word.ofNat]
  · rw [a1] at he; rw [← hres] at he
    rw [a2, a3, a4, he]; simp only [Option.isSome_some, if_true, Option.getD_some]
    exact ⟨val_ofNat hw, by simp, by simp⟩
  · rw [a1]; rw [← hres]
    have nfd : ¬ foundD (getDS r) := fun h => by
      rw [a5, if_pos h] at hf; exact hf (val_ofNat hw)
    refine ⟨by rw [a6, if_neg nfd], fun e he => ⟨fun h0 => nfd ⟨e, he, h0⟩, by rw [a7]; omega⟩⟩
theorem linv_skip {m₁ m₂ : ℕ} {L : ℕ} {live : ℕ → Bool}
    {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)} {V : List (Ent w)} (hL : 8 * L ≤ 2 ^ w)
    (hD : DVInv L live St V) {r : Regs w 1021} (hI : LInv V r) (hlive : live (lvOf r) = false)
    (hj : lvOf r + 1 < 2 ^ w) : LInv V (setLv r (lvOf r + 1)) := by
  have hK := kd_setLv r (lvOf r + 1)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := kd_lvOf hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a1, a4]; exact hI.rnone
  · rw [a1, a4, a5, a6]; exact hI.rsome
  · rw [a1, a2, a3, lv_set _ hj]
    intro hf
    refine ⟨(hI.nf hf).1, fun e he => ⟨((hI.nf hf).2 e he).1, ?_⟩⟩
    obtain ⟨σ, j, _, hl, hij, htl, _, _⟩ := res_live hL hD hI hf hI.kb he
    rw [htl]
    rcases Nat.lt_or_eq_of_le hij with h | h
    · omega
    · rw [← h] at hl; rw [hl] at hlive; cases hlive
  · rw [a1]; exact hI.kb
theorem ansL_cases (s : Regs w 1021) (hw : 1 < 2 ^ w) :
    (∀ i, i ≠ fdR → i ≠ anR → ansL s i = s i) ∧
      ((ansL s fdR).val = 1 ∨ (ansL s = s ∧ (s fdR).val ≠ 1 ∧ ¬ flagK s 1 ∧ ¬ flagK s 2)) := by
  have hne : fdR ≠ (anR : Fin (1021 + 3)) := by decide
  have u : ∀ x : Word w, (∀ i, i ≠ fdR → i ≠ anR →
      Function.update (Function.update s fdR (Word.ofNat w 1)) anR x i = s i) ∧
      (Function.update (Function.update s fdR (Word.ofNat w 1)) anR x fdR).val = 1 := fun x =>
    ⟨fun i h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1],
      by rw [Function.update_of_ne hne, Function.update_self]; exact val_ofNat hw⟩
  unfold ansL
  split_ifs with h1 h2 h3
  · exact ⟨fun _ _ _ => rfl, Or.inl h1⟩
  · exact ⟨(u _).1, Or.inl (u _).2⟩
  · exact ⟨(u _).1, Or.inl (u _).2⟩
  · exact ⟨fun _ _ _ => rfl, Or.inr ⟨rfl, h1, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩⟩
theorem linv_svU {m₁ m₂ : ℕ} {L : ℕ} {live : ℕ → Bool}
    {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)} {V : List (Ent w)} (hL : 8 * L ≤ 2 ^ w)
    (hw : 1 < 2 ^ w) (hD : DVInv L live St V) {s : Regs w 1021} (hI : LInv V s)
    (hj : lvOf s + 1 < 2 ^ w) : LInv V (svU s) ∧ lvOf (svU s) = lvOf s + 1 := by
  have hlv : lvOf (svU s) = lvOf s + 1 := by
    simp only [svU]; rw [lv_setPh, (disp_setLx _ 0).lv, lv_set _ hj]
  refine ⟨?_, hlv⟩
  have hK : KD (ansL s) (svU s) :=
    kd_trans (kd_setLv _ _) (kd_trans (kd_setLx _ _) (kd_setPh _ _))
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := kd_lvOf hK
  obtain ⟨hA, hC⟩ := ansL_cases s hw
  have c1 : ansL s adR = s adR := hA _ (by decide) (by decide)
  have c4 : ansL s rhR = s rhR := hA _ (by decide) (by decide)
  have c5 : ansL s rtR = s rtR := hA _ (by decide) (by decide)
  have c6 : ansL s rvR = s rvR := hA _ (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b1, b4, c1, c4]; exact hI.rnone
  · rw [b1, b4, b5, b6, c1, c4, c5, c6]; exact hI.rsome
  · rw [b1, b2, b3, c1, hlv]
    intro hf
    rcases hC with h | ⟨he, hf', n1, n2⟩
    · exact absurd h hf
    · rw [he]
      refine ⟨(hI.nf hf').1, fun e hfe => ⟨((hI.nf hf').2 e hfe).1, ?_⟩⟩
      obtain ⟨hrh, hrt, _⟩ := hI.rsome e hfe
      obtain ⟨σ, j, _, _, hij, htl, ht, _⟩ := res_live hL hD hI hf' hI.kb hfe
      rw [htl]
      rcases Nat.lt_or_eq_of_le hij with h | h
      · omega
      · rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd ⟨hrh, by rw [hrt, htl, h], by rw [hrt, h1]⟩ n1
        · exact absurd ⟨hrh, by rw [hrt, htl, h], by rw [hrt, h1]⟩ n2
  · rw [b1, c1]; exact hI.kb
theorem cmdOf_congr {r s : Regs w 1021} (h : KD r s) (hl : lvOf s = lvOf r) : cmdOf s = cmdOf r := by
  obtain ⟨a1, a2, _, a4, a5, _⟩ := kd_lvOf h
  have hf : ∀ k, flagK s k ↔ flagK r k := fun k => by unfold flagK; rw [a4, a5, hl]
  unfold cmdOf
  rw [a2, a1]
  by_cases h1 : (r fdR).val = 1
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases f1 : flagK r 1
    · rw [if_pos f1, if_pos ((hf 1).2 f1)]
    · rw [if_neg f1, if_neg (fun h => f1 ((hf 1).1 h))]
      by_cases f2 : flagK r 2
      · rw [if_pos f2, if_pos ((hf 2).2 f2)]
      · rw [if_neg f2, if_neg (fun h => f2 ((hf 2).1 h))]
noncomputable def callIn (a : APar w) (_c j : ℕ) (r : Regs w 1021) (m : Mem w) : Regs w 1021 :=
  ldU (setLx (ldW (a.csb j) (lvU a r) m 990) 990)
noncomputable def callOut (a : APar w) (c j : ℕ) (r : Regs w 1021) (m : Mem w) (ri : Regs w 990)
    (k : ℕ) : Regs w 1021 :=
  setLx (gpost (cLev a c j) (callIn a c j r m) ri k) 990
theorem lvU_full (a : APar w) (c j : ℕ) (r : Regs w 1021) (h : I3 c j r) (hj : j < a.L)
    (hf : a.full c j = true) : lvU a r = setPh r 4 := by
  simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_pos hf]
theorem lvU_empty (a : APar w) (c j : ℕ) (r : Regs w 1021) (h : I3 c j r) (hj : j < a.L)
    (hf : a.full c j = false) : lvU a r = setLv r (j + 1) := by
  simp only [lvU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_neg (by simp [hf])]
theorem callIn_kd (a : APar w) (c j : ℕ) (r : Regs w 1021) (m : Mem w) (h : I3 c j r) (hj : j < a.L)
    (hf : a.full c j = true) : KD r (callIn a c j r m) ∧ lvOf (callIn a c j r m) = lvOf r := by
  have e1 : callIn a c j r m =
      setG (setPh (setIn (setLx (ldW (a.csb j) (setPh r 4) m 990) 990)
        (cmdOf (setLx (ldW (a.csb j) (setPh r 4) m 990) 990))) 5) 0 := by
    simp only [callIn, ldU]; rw [lvU_full a c j r h hj hf]
  rw [e1]
  refine ⟨kd_trans (kd_trans (kd_trans (kd_trans (kd_setPh r 4) (kd_ldW _ _ _)) (kd_setLx _ _))
    (kd_trans (kd_setIn _ _) (kd_setPh _ _))) (kd_setG _ _), ?_⟩
  rw [(disp_setG _ _).lv, lv_setPh, (disp_setIn _ _).lv, (disp_setLx _ _).lv,
    (disp_ldW _ _ _ le_rfl).lv, lv_setPh]
theorem callOut_kd (a : APar w) (c j : ℕ) (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ)
    (h : I3 c j r) (hj : j < a.L) (hf : a.full c j = true) :
    KD r (callOut a c j r m ri k) ∧ lvOf (callOut a c j r m ri k) = lvOf r := by
  obtain ⟨k1, l1⟩ := callIn_kd a c j r m h hj hf
  have e1 : callOut a c j r m ri k = setLx (setLx (setPh (setG (ext (callIn a c j r m) ri)
      (gcnt (callIn a c j r m) + k)) 6) 0) 990 := rfl
  rw [e1]
  refine ⟨kd_trans k1 (kd_trans (kd_trans (kd_trans (kd_ext _ _) (kd_setG _ _)) (kd_trans
    (kd_setPh _ _) (kd_setLx _ _))) (kd_setLx _ _)), ?_⟩
  rw [(disp_setLx _ _).lv, (disp_setLx _ _).lv, lv_setPh, (disp_setG _ _).lv,
    (disp_ext (le_refl 990) _ _).lv, l1]
section level
variable {m₁ m₂ : ℕ} (a : APar w) {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)}
  {V : List (Ent w)} (c : ℕ)
theorem cmd_level (hL : 8 * a.L ≤ 2 ^ w) (hD : DVInv a.L (a.full c) St V) (j : ℕ) (r : Regs w 1021)
    (m : Mem w) (h : I3 c j r) (hI : LInv V r) (hj : j < a.L) (hf : a.full c j = true) :
    cmdOf (setLx (ldW (a.csb j) (lvU a r) m 990) 990) = lookupCmdX (St j).1 (St j).2 (qOf r) := by
  have hK : KD r (setLx (ldW (a.csb j) (lvU a r) m 990) 990) := by
    rw [lvU_full a c j r h hj hf]
    exact kd_trans (kd_trans (kd_setPh r 4) (kd_ldW _ _ _)) (kd_setLx _ _)
  have hl : lvOf (setLx (ldW (a.csb j) (lvU a r) m 990) 990) = lvOf r := by
    rw [lvU_full a c j r h hj hf, (disp_setLx _ _).lv, (disp_ldW _ _ _ le_rfl).lv, lv_setPh]
  rw [cmdOf_congr hK hl]
  have hlv : lvOf r = j := h.2.2.1
  refine cmdOf_eqF _ _ r fun hfd => ?_
  have := stF_level hL hD hI (by rw [hlv]; exact hj) (by rw [hlv]; exact hf) hfd hI.kb
  rw [hlv] at this; exact this
theorem ans_level (hL : 8 * a.L ≤ 2 ^ w) (hw : 1 < 2 ^ w) (hD : DVInv a.L (a.full c) St V) (j : ℕ)
    (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ) (h : I3 c j r) (hI : LInv V r)
    (hj : j < a.L) (hf : a.full c j = true) (hnf : (r fdR).val ≠ 1)
    (hK1 : KeyFun (St j).1) (hK2 : KeyFun (St j).2) :
    ansOf (ansL (callOut a c j r m ri k)) =
      combAnswer (St j).1 (St j).2 (some (r adR)) (answer (callOut a c j r m ri k)) := by
  obtain ⟨hK, hl⟩ := callOut_kd a c j r m ri k h hj hf
  obtain ⟨a1, a2, _, _, _, _⟩ := kd_lvOf hK
  have hI' := linv_congr hK hl hI
  have hlv : lvOf (callOut a c j r m ri k) = j := hl.trans h.2.2.1
  have hS := stV_level hL hD hI' (by rw [hlv]; exact hj) (by rw [hlv]; exact hf)
    (by rw [a2]; exact hnf) hI'.kb (by rw [hlv]; exact hK1) (by rw [hlv]; exact hK2)
  rw [hlv] at hS
  rw [ansL_eq _ _ hw _ (by rw [a2]; exact hnf) hS, a1]
end level
theorem riU_ne (hw : 1 ≤ w) (r : Regs w 1021) :
    getDS (riU r) = { getDS r with ne := neOf r } := by
  have hk : ∀ i : Fin 17, setPc (setMd (setPh (setDS (restoreG r) { getDS r with ne := neOf r })
      8) 0) 0 (dR i) = setDS (restoreG r) { getDS r with ne := neOf r } (dR i) := fun i => by
    have hi := i.isLt
    have n1 : dR i ≠ pcR := fun e => by
      have := congrArg Fin.val e; simp only [dR_val] at this; revert this; simp [pcR, cR]; omega
    have n2 : dR i ≠ mdR := fun e => by
      have := congrArg Fin.val e; simp only [dR_val] at this; revert this; simp [mdR, cR]; omega
    have n3 : dR i ≠ phR := fun e => by
      have := congrArg Fin.val e; simp only [dR_val] at this; revert this; simp [phR, cR]; omega
    simp only [setPc, setMd, setPh]
    rw [Function.update_of_ne n1, Function.update_of_ne n2, Function.update_of_ne n3]
  have e : getDS (riU r) = getDS (setDS (restoreG r) { getDS r with ne := neOf r }) := by
    simp only [getDS]; congr 1; funext i; exact hk i
  rw [e, getDS_setDS _ _ _ hw]
  have b := bd_getDS (w := w) r
  exact ⟨b.1, by have := b.2.1; show (getDS r).pos < 2 ^ w; have := Nat.two_pow_pos w; omega,
    by have := b.2.2; show (getDS r).j < 2 ^ w; have := Nat.two_pow_pos w; omega⟩
end Headline.DView
end
section
set_option autoImplicit false
namespace Headline.Contr
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.Access Headline.Rebuild Headline.DView
variable {w : ℕ}
theorem bOk_of_spec {m₁ m₂ L : ℕ} {live : ℕ → Bool}
    {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)} {σ : ℕ → ℕ → Bool} {U : Ent w → Prop}
    {B : List (Ent w)} (h : BSpec U B) (hU : ∀ e, key e < 2 ^ w - 1 → (U e ↔ LS L live St σ e))
    (hc : ∀ i, lvCnt i B ≤ m₁ + m₂) : BOk L live St σ B :=
  ⟨h.sorted, fun e he => (h.memb e he).trans (hU e he),
    fun k e hf hk e' hl hke => h.first k e hf hk e' ((hU e' (by rw [hke]; exact hk)).2 hl) hke, hc⟩
theorem mem_filter_real {e : Ent w} {B : List (Ent w)} (he : key e < 2 ^ w - 1) :
    e ∈ B.filter realE ↔ e ∈ B := by
  simp [List.mem_filter, realE, he]
theorem real_le_sum (L : ℕ) (B : List (Ent w))
    (hB : ∀ e ∈ B, key e < 2 ^ w - 1 → tagLev (e 1) < L) :
    B.countP realE ≤ ∑ i ∈ Finset.range L, lvCnt i B := by
  induction B with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih fun e he => hB e (List.mem_cons_of_mem _ he)
    simp only [lvCnt, List.countP_cons] at ih' ⊢
    rw [Finset.sum_add_distrib]
    by_cases hx : realE x = true
    · have hl := hB x List.mem_cons_self (by simpa [realE] using hx)
      have : (∑ i ∈ Finset.range L, if (realE x && decide (tagLev (x 1) = i)) = true then 1 else 0) = 1 := by
        simp only [hx, Bool.true_and, decide_eq_true_eq]
        rw [Finset.sum_ite_eq]; simp [hl]
      rw [this, if_pos hx]; omega
    · have : (∑ i ∈ Finset.range L, if (realE x && decide (tagLev (x 1) = i)) = true then 1 else 0) = 0 := by
        simp [hx]
      rw [this, if_neg hx]; omega
theorem bOk_real_le {m₁ m₂ L : ℕ} {live : ℕ → Bool}
    {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)} {σ : ℕ → ℕ → Bool} {B : List (Ent w)}
    (hL : 8 * L ≤ 2 ^ w) (h : BOk L live St σ B) : B.countP realE ≤ L * (m₁ + m₂) := by
  refine (real_le_sum L B fun e he hk => ?_).trans ?_
  · obtain ⟨i, hi, _, htl, _⟩ := ls_tag hL ((h.memb e hk).1 he)
    rw [htl]; exact hi
  · calc ∑ i ∈ Finset.range L, lvCnt i B ≤ ∑ _i ∈ Finset.range L, (m₁ + m₂) :=
          Finset.sum_le_sum fun i _ => h.cnt i
      _ = L * (m₁ + m₂) := by simp
theorem length_tgE {m : ℕ} (t : ℕ) (S : Fin m → Elem w) : (tgE t S).length ≤ m := by
  unfold tgE; exact (List.length_filterMap_le _ _).trans (by simp)
theorem length_lvE {m₁ m₂ : ℕ} (i : ℕ) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    (lvE i S₁ S₂).length ≤ m₁ + m₂ := by
  unfold lvE; rw [List.length_append]; exact Nat.add_le_add (length_tgE _ _) (length_tgE _ _)
theorem lvE_val {m₁ m₂ : ℕ} {i : ℕ} (hi : 8 * i + 2 < 2 ^ w) {S₁ : Fin m₁ → Elem w}
    {S₂ : Fin m₂ → Elem w} {e : Ent w} (he : e ∈ lvE i S₁ S₂) :
    (e 1).val = 8 * i + 1 ∨ (e 1).val = 8 * i + 2 := by
  rcases List.mem_append.1 he with h1 | h2
  · obtain ⟨_, _, _, _, rfl⟩ := (mem_tgE _ _ _).1 h1
    exact Or.inl (val_ofNat (by omega))
  · obtain ⟨_, _, _, _, rfl⟩ := (mem_tgE _ _ _).1 h2
    exact Or.inr (val_ofNat (by omega))
theorem lvE_lev {m₁ m₂ : ℕ} {i : ℕ} (hi : 8 * i + 2 < 2 ^ w) {S₁ : Fin m₁ → Elem w}
    {S₂ : Fin m₂ → Elem w} {e : Ent w} (he : e ∈ lvE i S₁ S₂) : tagLev (e 1) = i := by
  rcases lvE_val hi he with h | h
  · exact tagLev_of (k := 1) h (by norm_num)
  · exact tagLev_of (k := 2) h (by norm_num)
theorem lvM_tag {m₁ m₂ : ℕ} {i : ℕ} (hi : 8 * i + 8 ≤ 2 ^ w) {s : ℕ → Bool} {S₁ : Fin m₁ → Elem w}
    {S₂ : Fin m₂ → Elem w} {e : Ent w} (he : e ∈ lvM i s S₁ S₂) :
    tagLev (e 1) = i ∧ (tagSt (e 1) = 1 ∨ tagSt (e 1) = 2) ∧ (e 1).val < 8 * i + 8 := by
  rcases (mem_lvM hi s S₁ S₂ e).1 he with ⟨p, k, v, _, rfl⟩ | ⟨p, k, v, _, rfl⟩
  · have hb := Bool.toNat_le (s k.val)
    have hv : (tagE (8 * i + 1 + 4 * (s k.val).toNat) k v 1).val = 8 * i + 1 + 4 * (s k.val).toNat :=
      val_ofNat (by omega)
    unfold tagLev tagSt; rw [hv]; omega
  · have hb := Bool.toNat_le (s k.val)
    have hv : (tagE (8 * i + 2 + 4 * (s k.val).toNat) k v 1).val = 8 * i + 2 + 4 * (s k.val).toNat :=
      val_ofNat (by omega)
    unfold tagLev tagSt; rw [hv]; omega
theorem mem_LS {m₁ m₂ L : ℕ} {live : ℕ → Bool} {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)}
    {σ : ℕ → ℕ → Bool} {e : Ent w} :
    LS L live St σ e ↔ ∃ i < L, live i = true ∧ ∃ x ∈ lvE i (St i).1 (St i).2, mkS (σ i) x = e := by
  unfold LS lvM; simp only [List.mem_map]
def σR (p : RPar w) (c : ℕ) (σ : ℕ → ℕ → Bool) (V : List (Ent w)) (i k : ℕ) : Bool :=
  decide (keepL p c i) && (σ i k || hdFr V k)
theorem tagLev_stampE {e : Ent w} (h : (e 1).val / 8 * 8 + 8 ≤ 2 ^ w) :
    tagLev (stampE e 1) = tagLev (e 1) := by
  by_cases hb : (e 1).val / 4 % 2 = 1
  · have e1 : stampE e = e := by unfold stampE; rw [if_pos hb]
    rw [e1]
  · have h1 := stampE_1 (e := e) (by omega)
    rw [if_neg hb] at h1
    unfold tagLev; rw [h1]; omega
theorem tagLev_mkSt (V : List (Ent w)) {e : Ent w} (h : (e 1).val / 8 * 8 + 8 ≤ 2 ^ w) :
    tagLev (mkSt V e 1) = tagLev (e 1) := by
  unfold mkSt; split_ifs
  · exact tagLev_stampE h
  · rfl
theorem mkSt_mkS (V : List (Ent w)) (s : ℕ → Bool) {x : Ent w} (h : (x 1).val + 4 < 2 ^ w) :
    mkSt V (mkS s x) = mkS (fun k => s k || hdFr V k) x := by
  unfold mkSt; rw [key_mkS]
  unfold mkS
  by_cases h1 : s (key x) = true <;> by_cases h2 : hdFr V (key x) = true <;> simp [h1, h2, stampE_idem h]
theorem hdFr_append {F B : List (Ent w)} {k : ℕ} (hF : ∀ e ∈ F, tagSt (e 1) = 0)
    (hB : ∀ e ∈ B, key e = k → tagSt (e 1) ≠ 0) :
    hdFr (F ++ B) k = true ↔ ∃ e ∈ F, key e = k := by
  unfold hdFr
  rw [List.find?_append]
  cases hf : F.find? (fk k) with
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    simp only [Option.some_or, Option.map_some, beq_iff_eq, Option.some.injEq, decide_eq_true_eq]
    exact ⟨fun _ => ⟨e, he, key_of_find hf⟩, fun _ => hF e he⟩
  | none =>
    rw [List.find?_eq_none] at hf
    simp only [Option.none_or]
    constructor
    · intro h
      cases hb : B.find? (fk k) with
      | none => rw [hb] at h; simp at h
      | some e =>
        rw [hb] at h
        simp only [Option.map_some, beq_iff_eq, Option.some.injEq, decide_eq_true_eq] at h
        exact absurd h (hB e (List.mem_of_find?_eq_some hb) (key_of_find hb))
    · rintro ⟨e, he, hk⟩
      exact absurd (by simp [fk, hk]) (hf e he)
theorem hdFr_dv {m₁ m₂ L : ℕ} {live : ℕ → Bool} {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)}
    {σ : ℕ → ℕ → Bool} {F B : List (Ent w)} (hL : 8 * L ≤ 2 ^ w) (hF : ∀ e ∈ F, tagSt (e 1) = 0)
    (hB : BOk L live St σ B) {k : ℕ} (hk : k < 2 ^ w - 1) :
    hdFr (F ++ B) k = true ↔ ∃ e ∈ F, key e = k :=
  hdFr_append hF fun e he hke => by
    obtain ⟨i, _, _, _, _, ht⟩ := ls_tag hL ((hB.memb e (by rw [hke]; exact hk)).1 he)
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
theorem σR_tj (p : RPar w) (c : ℕ) (σ : ℕ → ℕ → Bool) (V : List (Ent w)) :
    σR p c σ V (p.tj c) = fun _ => false := by
  funext k; simp [σR, keepL]
theorem σR_keep (p : RPar w) (c : ℕ) (σ : ℕ → ℕ → Bool) (V : List (Ent w)) {i : ℕ} (h : keepL p c i) :
    σR p c σ V i = fun k => σ i k || hdFr V k := by
  funext k; simp [σR, h]
section reb
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (hS : Sched a p) (R : RCon a p m₁ m₂)
  (St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w))
noncomputable def stR (c : ℕ) (mb : Mem w) : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w) :=
  Function.update St (p.tj c)
    (readArrAt (a.cbase (p.tj c) + 3 * R.nT (p.tj c)) m₁ mb,
      readArrAt (a.cbase (p.tj c) + 3 * R.nT (p.tj c) + 3 * m₁) m₂ mb)
include hS in
theorem dvInv_rebuild (c : ℕ) (hdue : a.due c = true) (σ : ℕ → ℕ → Bool) (Bo : List (Ent w))
    (hBo : BOk a.L (a.full (c - 1)) St σ Bo) (mx : Mem w) (hx : arr mx (p.xout + R.xB) (R.nEo c) = Bo)
    (tA : OblivCircuit.Circuit.Tape (p.cA c)) (mb : Mem w)
    (hfr : arr mb R.d2 (R.n2 c) = arr (OblivCircuit.Circuit.run (p.cA c) tA mx) R.d2 (R.n2 c))
    (tC : OblivCircuit.Circuit.Tape (p.cC c)) :
    BOk a.L (a.full c) (stR a p R St c mb) (σR p c σ (vImg a p R c mx))
      (arr (OblivCircuit.Circuit.run (p.cC c) tC mb) p.src (R.nE c)) := by
  have hlt := hS.tj_lt c hdue
  have hL := hS.hL
  set V := vImg a p R c mx with hV
  have hk : (arr mx (p.xout + R.xB) (R.nEo c)).countP (kpS p c) ≤ R.n2 c := by
    rw [hx]
    refine le_trans ?_ ((bOk_real_le hL hBo).trans (R.hn2 c))
    exact List.countP_mono_left fun e _ h => by
      simp only [kpS, Bool.and_eq_true] at h; exact h.1.1
  have htg : ∀ e ∈ arr mx (p.xout + R.xB) (R.nEo c), realE e = true → (e 1).val < 8 * a.L := by
    rw [hx]; intro e he hr
    obtain ⟨_, _, _, _, h8, _⟩ := ls_tag hL ((hBo.memb e (by simpa [realE] using hr)).1 he)
    exact h8
  have hP := R.cA_D2 c tA mx hk htg
  rw [hx, show dview (fun b => mx (p.xout + b - p.xa0)) R.lvD (R.cD c) (p.xa0 + R.xB) (R.nEo c) = V
    from rfl] at hP
  have hlev : ∀ e ∈ Bo, realE e = true → (e 1).val / 8 * 8 + 8 ≤ 2 ^ w := by
    intro e he hr
    obtain ⟨i, hi, _, htl, _⟩ := ls_tag hL ((hBo.memb e (by simpa [realE] using hr)).1 he)
    unfold tagLev at htl; rw [htl]; omega
  have hD2 : ∀ e, key e < 2 ^ w - 1 →
      (e ∈ arr (OblivCircuit.Circuit.run (p.cA c) tA mx) R.d2 (R.n2 c) ↔
        ∃ e₀ ∈ Bo, kpS p c e₀ = true ∧ mkSt V e₀ = e) := by
    intro e he
    rw [← mem_filter_real he, hP.mem_iff, List.mem_map]
    simp only [List.mem_filter]
    exact ⟨fun ⟨e₀, ⟨h1, h2⟩, h3⟩ => ⟨e₀, h1, h2, h3⟩, fun ⟨e₀, h1, h2, h3⟩ => ⟨e₀, ⟨h1, h2⟩, h3⟩⟩
  have hnew : ∀ e, e ∈ lvE (p.tj c) (readArrAt (a.cbase (p.tj c) + 3 * R.nT (p.tj c)) m₁ mb)
      (readArrAt (a.cbase (p.tj c) + 3 * R.nT (p.tj c) + 3 * m₁) m₂ mb) ↔
      e ∈ lvM (p.tj c) (σR p c σ V (p.tj c)) (stR a p R St c mb (p.tj c)).1 (stR a p R St c mb (p.tj c)).2 := by
    intro e; rw [σR_tj, lvM_false]; simp [stR]
  refine bOk_of_spec (R.cC_B c tC mb) (fun e he => ?_) fun i => ?_
  swap
  ·
    have e1 : ∀ B : List (Ent w), lvCnt i B = (B.filter realE).countP (fun e => decide (tagLev (e 1) = i)) := by
      intro B; rw [List.countP_filter]; simp only [lvCnt, Bool.and_comm]
    rw [e1, (R.cC_perm c tC mb).countP_eq, List.countP_append, hfr, hP.countP_eq, List.countP_map]
    have hm : ((Bo.filter (kpS p c)).countP ((fun e => decide (tagLev (e 1) = i)) ∘ mkSt V)) =
        (Bo.filter (kpS p c)).countP (fun e => decide (tagLev (e 1) = i)) := by
      refine List.countP_congr fun e he => ?_
      rw [List.mem_filter] at he
      have hr : realE e = true := by simp only [kpS, Bool.and_eq_true] at he; exact he.2.1.1
      simp only [Function.comp, tagLev_mkSt V (hlev e he.1 hr)]
    rw [hm]
    by_cases hti : i = p.tj c
    · subst hti
      have h0 : (Bo.filter (kpS p c)).countP (fun e => decide (tagLev (e 1) = p.tj c)) = 0 := by
        refine List.countP_eq_zero.2 fun e he h => ?_
        simp only [List.mem_filter, kpS, Bool.and_eq_true, decide_eq_true_eq] at he h
        exact he.2.2.2 h
      rw [h0, Nat.zero_add]
      exact List.countP_le_length.trans ((List.length_filter_le _ _).trans (length_lvE _ _ _))
    · have h0 : ((lvE (p.tj c) (readArrAt (a.cbase (p.tj c) + 3 * R.nT (p.tj c)) m₁ mb)
          (readArrAt (a.cbase (p.tj c) + 3 * R.nT (p.tj c) + 3 * m₁) m₂ mb)).filter realE).countP
            (fun e => decide (tagLev (e 1) = i)) = 0 := by
        refine List.countP_eq_zero.2 fun e he h => ?_
        rw [List.mem_filter] at he
        have := lvE_lev (by omega) he.1
        simp only [decide_eq_true_eq] at h
        exact hti (h ▸ this)
      rw [h0, Nat.add_zero, List.countP_filter]
      refine le_trans (List.countP_mono_left fun e _ h => ?_) (hBo.cnt i)
      simp only [kpS, Bool.and_eq_true] at h ⊢
      exact ⟨h.2.1.1, h.1⟩
  rw [hfr, hD2 e he, hnew]
  constructor
  · rintro (⟨e₀, hm, hkp, rfl⟩ | hn)
    · have hr : realE e₀ = true := by simp only [kpS, Bool.and_eq_true] at hkp; exact hkp.1.1
      obtain ⟨i, hi, hl, x, hxm, rfl⟩ := mem_LS.1 ((hBo.memb _ (by simpa [realE] using hr)).1 hm)
      have h8 : 8 * i + 8 ≤ 2 ^ w := by omega
      have hxt := lvE_val (by omega) hxm
      have hti : tagLev (mkS (σ i) x 1) = i :=
        (lvM_tag h8 (List.mem_map.2 ⟨x, hxm, rfl⟩ : mkS (σ i) x ∈ lvM i (σ i) (St i).1 (St i).2)).1
      have hkeep : keepL p c i := by
        simp only [kpS, Bool.and_eq_true, decide_eq_true_eq] at hkp; rw [hti] at hkp; exact hkp.2
      refine ⟨i, hi, ?_, ?_⟩
      · rw [hS.full_reb c hdue i, hl, hkeep.1]; simp [hkeep.2]
      · simp only [stR]; rw [Function.update_of_ne hkeep.2, σR_keep p c σ V hkeep,
          mkSt_mkS V (σ i) (by rcases hxt with h | h <;> omega)]
        exact List.mem_map.2 ⟨x, hxm, rfl⟩
    · exact ⟨p.tj c, hlt, by rw [hS.full_reb c hdue]; simp, hn⟩
  · rintro ⟨i, hi, hl, hei⟩
    by_cases hti : i = p.tj c
    · subst hti; right; exact hei
    · left
      simp only [stR] at hei; rw [Function.update_of_ne hti] at hei
      rw [hS.full_reb c hdue i] at hl
      simp [hti] at hl
      have hkeep : keepL p c i := ⟨hl.2, hti⟩
      rw [σR_keep p c σ V hkeep] at hei
      obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hei
      have h8 : 8 * i + 8 ≤ 2 ^ w := by omega
      have hxt := lvE_val (by omega) hxm
      have hm0 : mkS (σ i) x ∈ lvM i (σ i) (St i).1 (St i).2 := List.mem_map.2 ⟨x, hxm, rfl⟩
      obtain ⟨hti0, hst0, _⟩ := lvM_tag h8 hm0
      have hke : key (mkS (σ i) x) = key (mkS (fun k => σ i k || hdFr V k) x) := by rw [key_mkS, key_mkS]
      refine ⟨mkS (σ i) x, (hBo.memb _ (by rw [hke]; exact he)).2 ⟨i, hi, hl.1, hm0⟩, ?_,
        mkSt_mkS V (σ i) (by rcases hxt with h | h <;> omega)⟩
      simp only [kpS, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨by unfold realE; rw [hke]; simpa using he, by omega⟩, by rw [hti0]; exact hkeep⟩
end reb
end Headline.Contr
end
section
set_option autoImplicit false
namespace Headline.PCorr
open OblivRAM OblivRAMLib Headline.Dict Headline.PExec
variable {w K NP : ℕ}
variable {σ : Type} (NP)
def AddrRun (p : List (LIns σ w)) (s : σ) (mL : Mem w) : Prop :=
  ∀ q ∈ (lexec p s mL).2.2, q.2.1 < NP
end Headline.PCorr
end
section
set_option autoImplicit false
namespace Headline.Ghost
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.DOpP Headline.GCall Headline.XLoop Headline.Seg Headline.Frame Headline.PCorr Headline.Access Headline.DView Headline.CCall
variable {w : ℕ}
theorem entU_ad (r : Regs w 1021) : entU r adR = r 1 := by
  simp (config := {decide := true}) only [entU, setPc, setMd, setPh, setDS, adR, cR,
    Function.update_apply, if_false]
  rfl
theorem getDS_entU (hw : 1 ≤ w) (r : Regs w 1021) :
    getDS (entU r) = { getDS r with key := (r 1).val } := by
  have hB : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  simp only [entU]
  rw [getDS_setPc, getDS_setMd]
  unfold setPh
  rw [getDS_upd _ _ _ (by decide), getDS_setDS']
  refine nrm_eq_of_bd hB hw _ ⟨(r 1).isLt, ?_, ?_⟩
  · have := (bd_getDS (Function.update (Function.update (Function.update r opR (r 0)) adR (r 1)) daR
      (r 2))).2.1
    rw [getDS_upd _ _ _ (by decide), getDS_upd _ _ _ (by decide), getDS_upd _ _ _ (by decide)] at this
    exact this
  · have := (bd_getDS (Function.update (Function.update (Function.update r opR (r 0)) adR (r 1)) daR
      (r 2))).2.2
    rw [getDS_upd _ _ _ (by decide), getDS_upd _ _ _ (by decide), getDS_upd _ _ _ (by decide)] at this
    exact this
section acc
theorem addrRun_of {σ : Type} {B NP : ℕ} {p : List (LIns σ w)} (h : AddrAll B p) (hB : B ≤ NP)
    (s : σ) (mL : Mem w) : AddrRun NP p s mL := fun q hq => lt_of_lt_of_le (h s mL q hq) hB
end acc
end Headline.Ghost
end
section
set_option autoImplicit false
namespace Headline.HSched
open Headline.Access Headline.Rebuild Headline.GRun
theorem fullR_ge (K : ℕ) (hK : 0 < K) : ∀ r i, K ≤ i → fullR K r i = false
  | 0, _, _ => rfl
  | r + 1, i, hi => by
    have := tgt_lt hK (r + 1)
    simp only [fullR, fullR_ge K hK r i hi, Bool.false_and, Bool.false_or, decide_eq_false_iff_not]
    omega
theorem bt_tgt (K : ℕ) {r : ℕ} (hr : 1 ≤ r) : bt K r (tgt K r) = r :=
  Nat.findGreatest_eq ⟨hr, rfl⟩
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.GKey
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.DOpP Headline.GCall Headline.XLoop Headline.Seg Headline.Frame Headline.PCorr Headline.Access Headline.DView Headline.CCall Headline.Ghost
variable {w : ℕ}
theorem kd_lvU (a : APar w) (r : Regs w 1021) : KD r (lvU a r) := by
  unfold lvU
  split_ifs
  · exact kd_setPh _ _
  · exact kd_setLv _ _
  · exact kd_trans (kd_setPh _ _) (kd_setLx _ _)
theorem entU_op (r : Regs w 1021) : entU r opR = r 0 := by
  simp (config := {decide := true}) only [entU, setPc, setMd, setPh, setDS, adR, opR, daR, cR,
    Function.update_apply, if_false]
  rfl
theorem entU_da (r : Regs w 1021) : entU r daR = r 2 := by
  simp (config := {decide := true}) only [entU, setPc, setMd, setPh, setDS, adR, opR, daR, cR,
    Function.update_apply, if_false]
  rfl
end Headline.GKey
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section rpf
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
noncomputable def pfD_sReb (c : ℕ) (hdue : a.due c = true) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sReb a O hw c hdue) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) (dueU a) _ _ (qi_ph10 a _ c) (dueU_hu a) (dueU_lo a)
noncomputable def pfD_sEntR (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sEntR a p O hw c) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) r10U _ _ (qi_L0 a _ 12 c) hm_r10U.1 hm_r10U.2
noncomputable def pfD_sXe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sXe a p O hw c) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) _ _ _ (qi_Z a _ 13 c) ((hm_setLx 0).comp (hm_setPh 13)).1
    ((hm_setLx 0).comp (hm_setPh 13)).2
noncomputable def pfD_sSpR (c : ℕ) (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sSpR a p O hw c) (.win 0) .spl 0 :=
  PFormD.det _ _ _ _ _ _ _ (.win 0) .spl 991 _ _ _ (qi_Z a _ 14 c) fun _ _ _ _ _ _ _ hJ _ =>
    ⟨jr_spill a.baseP a.SpP a.sbP hdis 0 spR hm_spR.1 hJ, rfl⟩
noncomputable def pfD_sZP (c : ℕ) (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sZP a p O hw c) .spl (.win 0) 0 :=
  PFormD.det _ _ _ _ _ _ _ .spl (.win 0) 991 _ _ _ (qi_L0 a _ 27 c) fun _ _ _ _ _ _ _ hJ _ =>
    ⟨jr_reload a.baseP a.SpP a.sbP hdis bI hm_bI.1 hm_bI.2 hJ, rfl⟩
noncomputable def pfD_sCEnd (md : Md) (k : ℕ) (cf : ℕ → PerfORAM.EmbedR.Circ w) (c : ℕ)
    (nx : Regs w 1021 → Regs w 1021) (Q : Regs w 1021 → Prop)
    (hs : ∀ r, ¬ IsDead r → phOf r = k → (oramM (withR a p)).step r = cOp (cf (ctrOf r)) nx r)
    (hQ : ∀ r, phOf r = k → Ok c r → Q (nx r)) (hQI : QI a.baseP a.SpP a.sbP md Q) (hnx : HiMap nx) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCEnd _ O k cf c nx Q hs hQ) md md 0 :=
  PFormD.skip _ _ _ _ _ _ _ md nx _ _ hQI hnx.1 hnx.2
noncomputable def pfD_sCAe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCAe a p O hw c) .spl .spl 0 :=
  pfD_sCEnd a p O fP .spl 15 p.cA c _ _ _ _ (qi_I16 a _ c 0)
    ((hm_setLv 0).comp ((hm_setLx 0).comp (hm_setPh 16)))
noncomputable def pfD_sCBe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCBe a p O hw c) .spl .spl 0 :=
  pfD_sCEnd a p O fP .spl 20 p.cB c _ _ _ _ (qi_Z a _ 21 c) ((hm_setLx 0).comp (hm_setPh 21))
noncomputable def pfD_sCCe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCCe a p O hw c) .spl .spl 0 :=
  pfD_sCEnd a p O fP .spl 25 p.cC c _ _ _ _ (qi_Z a _ 26 c) ((hm_setLx 0).comp (hm_setPh 26))
noncomputable def pfD_sBe (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sBe a p O hw c) (.win 0) (.win 0) 0 :=
  PFormD.skip _ _ _ _ _ _ _ (.win 0) _ _ _ (qi_P11' a _ c) (hm_setPh 11).1 (hm_setPh 11).2
end rpf
end Headline.PRun
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section gen
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021}
  {O : Oracle w}
noncomputable def PFormD.congr {P Q P' Q' : Regs w 1021 → Prop} {S : PhS N O P Q} {S' : PhS N O P' Q'}
    {mi mo : Md} {n : ℕ} (hP : ∀ r, P r → P' r) (hQ : ∀ r, Q' r → Q r)
    (h : ∀ G r m, P r → S.W G r m = S'.W G r m) (hS : PFormD bP SpP sbP MP fP NP hNP S' mi mo n) :
    PFormD bP SpP sbP MP fP NP hNP S mi mo n := by
  refine ⟨hS.V, hS.ν, hS.prog, ?_⟩
  obtain ⟨V, ν, prog, hc, hd, hu, hW⟩ := hS
  dsimp only
  refine ⟨hc, hd, fun rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h1 h2 => ?_,
    fun G hG rh mh rP mP r m t0 y hr hJ hz => ?_⟩
  · obtain ⟨q1, z1⟩ := hu rh mh rP mP r m t0 y (hP r hr) hJ hz v x' rP' mP' hs rh' mh' t' h1 h2
    exact ⟨hQ _ q1, z1⟩
  · rw [h G r m hr]
    exact hW G (fun rh mh rP mP r m hq => hG rh mh rP mP r m (hQ r hq)) rh mh rP mP r m t0 y (hP r hr)
      hJ hz
noncomputable def PFormD.chainN (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ)
    (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j)) :
    ∀ k, PFormD bP SpP sbP MP fP NP hNP (PhS.chain I s k) md md (∑ j ∈ Finset.range k, n j)
  | 0 => PFormD.idS bP SpP sbP MP fP NP hNP md (hI 0)
  | k + 1 => PFormD.cnt_eq (PFormD.comp bP SpP sbP MP fP NP hNP (PFormD.chainN I s md hI n h k) (h k) (hI k))
      (Finset.sum_range_succ n k).symm
end gen
section glue
variable (bP SpP sbP : ℕ)
variable (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
noncomputable def PFormD.glue (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop) (g : GOp w) (j : ℕ)
    (hs : ∀ r, P r → N.step r = glOp g j r) (hQ : ∀ r m, P r → Q (Flat.glS g j r m).1)
    (hQI : QI bP SpP sbP (.win 0) Q) (hg : GAv bP SpP sbP g) :
    PFormD bP SpP sbP MP fP NP hNP (PhS.glue N O P Q g j hs hQ) (.win 0) (.win 0) 0 :=
  PFormD.det bP SpP sbP MP fP NP hNP (.win 0) (.win 0) 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJ _ =>
    jr_glue bP SpP sbP g j hg hJ
end glue
section loop
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
include hdis hInP hInX hlen hn hst hgl hw hC hI in
noncomputable def PFormD.loop (hPhi : ∀ r r', PForm.HiEq r r' → InP r → InP r') (hG : ∀ j < n, GAv bP SpP sbP (g j)) :
    PFormD bP SpP sbP MP fP NP hNP
      (PhS.loop N O fP MP bP SpP C NP hNP q g n InP hInP hInX hlen hn hst hgl hw hC hI) (.win 0) (.win 0)
      (∑ j ∈ Finset.range n, Dict.cnt (q j)) := by
  have hLI : ∀ j, QI bP SpP sbP (.win 0) (LI InP j) := fun j =>
    qi_hi _ _ _ _ _ fun r r' h hq => by
      obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h 0
      exact ⟨⟨hPhi r r' h hq.1.1, e2 ▸ hq.1.2⟩, e4 ▸ hq.2.1, e5 ▸ hq.2.2⟩
  have hit : ∀ j, PFormD bP SpP sbP MP fP NP hNP
      (itS bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI j) (.win 0) (.win 0)
      (if j < n then Dict.cnt (q j) else 0) := by
    intro j
    delta itS
    refine PFormD.dite (fun hj => ?_) (fun hj => ?_)
    · have h := PFormD.comp bP SpP sbP MP fP NP hNP
        (PFormD.dop bP SpP sbP MP fP NP hNP hdis C (q j) (fun r => InP r ∧ lxOf r = j)
          (inDj_stab InP hInP j) (fun r h h' => hst j r hj h.1 h.2 h') hw (hlen j hj) hC (hI j hj) 0
          (qi_hi _ _ _ _ _ fun r r' h hq => by
            obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h 0
            exact ⟨⟨hPhi r r' h hq.1.1, e2 ▸ hq.1.2⟩, e4 ▸ hq.2.1, e5 ▸ hq.2.2⟩))
        (PFormD.glue bP SpP sbP MP fP NP hNP N O _ _ (g j) j
          (fun r h => hgl j r hj h.1.1 h.1.2 h.2.1 h.2.2)
          (fun r m h => glue_LI q g n InP hInP hInX hn j hj r m h) (hLI (j + 1)) (hG j hj))
        (qi_hi _ _ _ _ _ fun r r' h hq => by
            obtain ⟨-, e2, -, e4, e5, -, -⟩ := hiR h 0
            exact ⟨⟨hPhi r r' h hq.1.1, e2 ▸ hq.1.2⟩, e4 ▸ hq.2.1, e5 ▸ hq.2.2⟩)
      exact PFormD.cnt_eq h (by rw [if_pos hj]; rfl)
    · exact PFormD.cnt_eq (PFormD.bot bP SpP sbP MP fP NP hNP _ _) (by rw [if_neg hj])
  have hch0 := PFormD.chainN bP SpP sbP MP fP NP hNP (LI InP) _ (.win 0) hLI _ hit n
  have hs : (∑ j ∈ Finset.range n, if j < n then Dict.cnt (q j) else 0) =
      ∑ j ∈ Finset.range n, Dict.cnt (q j) :=
    Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj)
  have hch := PFormD.cnt_eq hch0 hs
  refine PFormD.congr bP SpP sbP MP fP NP hNP (fun r h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    (fun r h => ⟨h.1.1, h.1.2, h.2⟩) (fun G r m _ => ?_) hch
  have e := loop_chainW bP SpP MP fP NP hNP N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI G n 0
    (Nat.add_zero n)
  rw [Nat.add_zero] at e
  show lpWG O fP MP bP SpP C NP hNP q g G n 0 r m = _
  rw [← e]
  rfl
end loop
section circ
open PerfORAM.EmbedR
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
noncomputable def PFormD.circ (P Q : Regs w 1021 → Prop) (c : Circ w) (Qc : Regs w 1021 → Prop)
    (hQc : ∀ r r' : Regs w 1021, (∀ i, KeptR i → r' i = r i) → Qc r → Qc r')
    (hM : ∀ r, Qc r → gateAt c (idx r) ≠ none → N.step r = embedStep c r)
    (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
    (kpre : ℕ) (d : Regs w 1021 → Mem w → Regs w 1021 × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 m (d r m).2 kpre)
    (hdQ : ∀ r m, P r → Qc (d r m).1 ∧ Clean (d r m).1 ∧ idx (d r m).1 = 0)
    (hQ : ∀ r m, P r → Q (setIdx (d r m).1 c.length))
    (hdJ : ∀ rh mh rP mP r m, P r → JR bP SpP sbP .spl rh mh rP mP r m →
      PForm.HiEq (d r m).1 (d rh mh).1 ∧ (d r m).2 = (d rh mh).2)
    (hgate : ∀ g ∈ c, ∀ i, ¬ PS bP SpP sbP (g.addr i)) (hQI : QI bP SpP sbP .spl Q) :
    PFormD bP SpP sbP MP fP NP hNP (PhS.circ N O P Q c Qc hQc hM hlen hk hm h2k kpre d hd hdQ hQ) .spl .spl 0 := by
  let dt : OblivCircuit.Circuit.Tape c → Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace :=
    fun t r m => (setIdx (d r m).1 c.length, OblivCircuit.Circuit.run c t m, (d r m).2 ++ circTrace c)
  have hJt : ∀ t rh mh rP mP r m, P r → JR bP SpP sbP .spl rh mh rP mP r m →
      JR bP SpP sbP .spl (dt t rh mh).1 (dt t rh mh).2.1 rP mP (dt t r m).1 (dt t r m).2.1 := by
    intro t rh mh rP mP r m hr hJ
    refine ⟨hiEq_setIdx (hdJ _ _ _ _ _ _ hr hJ).1 _, ?_⟩
    show OblivCircuit.Circuit.run c t m = _
    rw [hJ.2]
    exact run_ovl bP SpP sbP c hgate t rP mh mP
  refine ⟨OblivCircuit.Circuit.Tape c, PMF.uniformOfFintype _, fun t => [PIns.up (detU (dt t))],
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; rfl
  · intro rh mh rP mP r m t0 y hr hJr hz v x' rP' mP' hs rh' mh' t' h hx
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, h3, -⟩ := h
    subst rP' mP'
    simp only [detU, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, -⟩ := hx
    exact ⟨hQI _ _ _ _ _ _ (hJt v rh mh rP mP r m hr hJr) (hQ r m hr), hz⟩
  · intro G hG rh mh rP mP r m t0 y hr hJr hz
    show ((PMF.uniformOfFintype _).bind fun t => (G (setIdx (d r m).1 c.length)
      (OblivCircuit.Circuit.run c t m)).map (Machine.appendOut ((d r m).2 ++ circTrace c))).map
        (appendOut t0) = _
    rw [PMF.map_bind]
    congr 1; funext t
    rw [qexec_up1, PMF.pure_bind]
    have e := hG _ _ _ _ _ _ (hQ r m hr) (hJt t rh mh rP mP r m hr hJr) hz
    simp only [dt] at e
    rw [e, PMF.map_comp, appendOut_appendOut, (hdJ _ _ _ _ _ _ hr hJr).2]
    rfl
end circ
end Headline.PRun
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.Access Headline.Rebuild
variable {w : ℕ}
section rpf
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hdis in
noncomputable def pfD_sXl (c : ℕ) (hnX : p.nX < 2 ^ w) (hCX : p.CX c < 2 ^ w * 2 ^ w)
    (hxo : ∀ j < p.nX, Av a (p.xout + j)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sXl a p O hw fP c hnX hCX) (.win 0) (.win 0)
      (∑ j ∈ Finset.range p.nX, Dict.cnt (qX (w := w) p.xa0 j)) := by
  delta sXl
  exact PFormD.loop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis _ O _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inL_hi 12 c) fun j hj => hxo j hj
include hdis in
noncomputable def pfD_sBl (c : ℕ) (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w)
    (hsr : ∀ j < p.nB c + 1, Av a (p.src + j)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sBl a p O hw fP c hnB hCB) (.win 0) (.win 0)
      (∑ j ∈ Finset.range (p.nB c + 1), Dict.cnt (qB (w := w) p.bB j)) := by
  delta sBl
  exact PFormD.loop a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP hdis _ O _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inL_hi 27 c) fun j hj => hsr j hj
noncomputable def pfD_sCirc (N : Machine w 1021) (k : ℕ) (hk : k + 1 < 2 ^ w) (cf : ℕ → PerfORAM.EmbedR.Circ w)
    (c : ℕ) (hz : ∀ r, ¬ IsDead r → phOf r = k → N.step r = zC k r)
    (hcs : ∀ r, ¬ IsDead r → phOf r = k + 1 →
      (PerfORAM.EmbedR.gateAt (cf (ctrOf r)) (PerfORAM.EmbedR.idx r)).isSome = true →
      N.step r = PerfORAM.EmbedR.embedStep (cf (ctrOf r)) r)
    (hcc : COk (cf c)) (hgate : ∀ g ∈ cf c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCirc N O hw k hk cf c hz hcs hcc) .spl .spl 0 := by
  delta sCirc
  exact PFormD.circ a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP N O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun rh mh rP mP r m _ hJ => ⟨hi_prep k hJ.1, rfl⟩) hgate (qi_CE a .spl (k + 1) (cf c) c)
noncomputable def pfD_sCA (c : ℕ) (hcc : COk (p.cA c)) (hg : ∀ g ∈ p.cA c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCA a p O hw c hcc) .spl .spl 0 :=
  pfD_sCirc a O hw fP _ 14 _ p.cA c _ _ hcc hg
noncomputable def pfD_sCB (c : ℕ) (hcc : COk (p.cB c)) (hg : ∀ g ∈ p.cB c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCB a p O hw c hcc) .spl .spl 0 :=
  pfD_sCirc a O hw fP _ 19 _ p.cB c _ _ hcc hg
noncomputable def pfD_sCC (c : ℕ) (hcc : COk (p.cC c)) (hg : ∀ g ∈ p.cC c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sCC a p O hw c hcc) .spl .spl 0 :=
  pfD_sCirc a O hw fP _ 24 _ p.cC c _ _ hcc hg
noncomputable def pfD_sBld (fB : ℕ → ℕ) (c : ℕ) (hC : p.cCB (p.tj c) < 2 ^ w * 2 ^ w)
    (hl : ∀ x, ((a.csb (p.tj c) ≤ x ∧ x < a.csb (p.tj c) + 990) ∨
      (a.cbase (p.tj c) ≤ x ∧ x < a.cbase (p.tj c) + a.cSp (p.tj c))) →
      (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sBld a p O hw fB c hC) .spl .spl 0 := by
  delta sBld PhS.bcall
  refine PFormD.pcall a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP _ _ _ _ O _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun rh mh rP mP r m _ hJ => ⟨bnx_hi _ _ (r0_zW hJ.1), rfl, hJ.2⟩)
    (fun rP mh mP => view_spl a.baseP a.SpP a.sbP (cBld a p c) (a.csb (p.tj c)) hl rfl)
    (fun X mh rP mP mi => ?_)
  simp only [Prod.mk.injEq, true_and, and_true]
  exact mem_after_spl a.baseP a.SpP a.sbP (cBld a p c) (a.csb (p.tj c)) hl rfl X mi
end rpf
section whole
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
include hdis hlay in
noncomputable def pfD_rbS (c : ℕ) (H : RHyp a p c) (HL : RLay a p c) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (rbS a p O fP fB fE c H) (.win 0) (.win 0) (nRb p c) := by
  have hw := H.hw
  refine PFormD.cnt_eq (PFormD.comp _ _ _ _ _ _ _ (pfD_sEntR a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sXl a p O hw fP hdis c H.hnX H.hCX HL.xo)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sXe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sSpR a p O hw fP c hdis)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCA a p O hw fP c H.hA HL.gA)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCAe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (PFormD.chain _ _ _ _ _ _ _ (I16 c) _ .spl (fun j => qi_I16 a _ c j)
        (pfD_sLevX a p O hw fP hlay fE H.hLw H.hcCE c) a.L)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sXEnd a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCB a p O hw fP c H.hB HL.gB)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCBe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sBld a p O hw fP fB c H.hcCB HL.tj)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCC a p O hw fP c H.hC HL.gC)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sCCe a p O hw fP c)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sZP a p O hw fP c hdis)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sBl a p O hw fP hdis c H.hnB H.hCB HL.sr)
      (pfD_sBe a p O hw fP c) (qi_LE a _ _ 27 c))
      (qi_L0 a _ 27 c)) (qi_Z a _ 26 c)) (qi_CE a _ 25 _ c)) (qi_Z a _ 24 c)) (qi_Z a _ 21 c))
      (qi_CE a _ 20 _ c)) (qi_Z a _ 19 c)) (qi_I16 a _ c a.L)) (qi_I16 a _ c 0)) (qi_CE a _ 15 _ c))
      (qi_Z a _ 14 c)) (qi_Z a _ 13 c)) (qi_LE a _ _ 12 c)) (qi_L0 a _ 12 c)) ?_
  unfold nRb
  omega
include hdis hlay in
noncomputable def pfD_accR (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true)
    (HL : RLay a p (c + 1)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accR a p O fP fB fE fC c H Hr hdue) (.win 3) (.win 2)
      (Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + nRb p (c + 1)) := by
  refine PFormD.cnt_eq (PFormD.comp _ _ _ _ _ _ _
    (pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII)
    (PFormD.comp _ _ _ _ _ _ _ (pfD_sReb (withR a p) O H.hw fP (c + 1) hdue)
      (PFormD.comp _ _ _ _ _ _ _ (pfD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL)
        (pfD_sAns (withR a p) O H.hw fP (c + 1)) (qi_P11' a _ (c + 1)))
      (qi_R10 a _ (c + 1))) (qi_P9 (withR a p) _ (c + 1))) ?_
  dsimp only [withR]
  omega
end whole
section fam
variable (a : APar w) (p : RPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
variable (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HL : ∀ c, a.due c = true → RLay a p c)
include hdis hlay HL in
noncomputable def pfD_accFam (O : Oracle w) (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accFam a p O fP fB fE fC c) (.win 3) (.win 2)
      (nR a p c) := by
  delta accFam
  refine PFormD.dite (fun h => ?_) (fun h => ?_)
  · delta accX
    refine PFormD.dite (fun hd => ?_) (fun hd => ?_)
    · exact PFormD.cnt_eq (pfD_accR a p O fP fB fE fC hdis hlay c h.1 (h.2 hd) hd (HL (c + 1) hd))
        (by unfold nR; rw [if_pos h, if_pos hd])
    · exact PFormD.cnt_eq (pfD_accF (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hdis hlay h.1.hc h.1.hCP
        h.1.hlL h.1.hlI h.1.hIL h.1.hII _) (by unfold nR; rw [if_pos h, if_neg hd]; dsimp only [withR]; omega)
  · exact PFormD.cnt_eq (PFormD.bot _ _ _ _ _ _ _ _ _) (by unfold nR; rw [if_neg h])
include hdis hlay HL in
noncomputable def pfoD_accFam (O : Oracle w) (c : ℕ) :
    PFormOD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (accFam a p O fP fB fE fC c) (.win 3) (.win 2)
      (nR a p c) :=
  PFormD.obs _ _ _ _ _ _ _ (pfD_accFam a p fP fB fE fC hdis hlay HL O c) (lin_accFam a p O fP fB fE fC c)
end fam
end Headline.PRun
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ} {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
  {N : Machine w 1021} {O : Oracle w}
theorem PFormD.ofEq_prog {P Q : Regs w 1021 → Prop} {S S' : PhS N O P Q} {mi mo : Md} {n : ℕ}
    (e : S = S') (h : PFormD bP SpP sbP MP fP NP hNP S' mi mo n) :
    (PFormD.ofEq e h).V = h.V ∧ HEq (PFormD.ofEq e h).ν h.ν ∧ HEq (PFormD.ofEq e h).prog h.prog :=
  ⟨rfl, HEq.rfl, HEq.rfl⟩
theorem PFormD.dite_neg {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) (h : ¬c) :
    @PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo n d1 d2 =
      PFormD.ofEq (dif_neg h) (d2 h) := dif_neg h
end Headline.PForm
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PProc Headline.PForm Headline.Seg Headline.Access Headline.Rebuild
variable {w : ℕ}
section famE
variable (a : APar w) (p : RPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HL : ∀ c, a.due c = true → RLay a p c)
noncomputable def VAcc (O : Oracle w) (c : ℕ) : Type := (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).V
noncomputable def νAcc (O : Oracle w) (c : ℕ) : PMF (VAcc a p fP fB fE fC hdis hlay HL O c) :=
  (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).ν
noncomputable def progAcc (O : Oracle w) (c : ℕ) :
    VAcc a p fP fB fE fC hdis hlay HL O c → List (PIns (CS w) w) :=
  (pfoD_accFam a p fP fB fE fC hdis hlay HL O c).prog
include hdis hlay HL in
theorem accFam_dataR (O : Oracle w) (c : ℕ) (Φ : ∀ V : Type, PMF V → (V → List (PIns (CS w) w)) → Prop)
    (h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1))) (hd : a.due (c + 1) = true)
    (hΦ : Φ _ (pfD_accR a p O fP fB fE fC hdis hlay c h.1 (h.2 hd) hd (HL (c + 1) hd)).ν
      (pfD_accR a p O fP fB fE fC hdis hlay c h.1 (h.2 hd) hd (HL (c + 1) hd)).prog) :
    Φ _ (νAcc a p fP fB fE fC hdis hlay HL O c) (progAcc a p fP fB fE fC hdis hlay HL O c) := by
  show Φ _ (pfD_accFam a p fP fB fE fC hdis hlay HL O c).ν (pfD_accFam a p fP fB fE fC hdis hlay HL O c).prog
  unfold pfD_accFam
  rw [PFormD.dite_pos _ _ h]
  dsimp only [PFormD.ofEq]
  rw [PFormD.dite_pos _ _ hd]
  exact hΦ
end famE
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.WIdeal
open OblivRAM Headline.Dict Headline.PExec Headline.PProc
variable {w : ℕ}
section ievl
variable {σ : Type} (NP : ℕ) (hNP : 0 < NP)
theorem ievl_len : ∀ (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w) (S : ℕ → Trace) (i : ℕ),
    (ievl NP hNP p s D S i).2.2.1.length = cntQ p := by
  intro p
  induction p with
  | nil => intro s D S i; rfl
  | cons ins p ih =>
    intro s D S i
    cases ins with
    | up u => exact ih _ D S i
    | acc q u => simp only [ievl, List.length_cons, cntQ, ih]
end ievl
section coup
variable {α β γ δ : Type}
theorem bind_le_of_coupling (μ : PMF α) (ν : PMF β) (κ : PMF (α × β)) (hμ : κ.map Prod.fst = μ)
    (hν : κ.map Prod.snd = ν) (f : α → PMF γ) (g : β → PMF δ) (c : γ) (d : δ)
    (h : ∀ ab ∈ κ.support, f ab.1 c ≤ g ab.2 d) : (μ.bind f) c ≤ (ν.bind g) d := by
  rw [← hμ, ← hν, PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun ab => ?_
  by_cases hab : ab ∈ κ.support
  · exact mul_le_mul' le_rfl (h ab hab)
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 hab, zero_mul, zero_mul]
end coup
end Headline.WIdeal
end
section
set_option autoImplicit false
namespace Headline.WSys
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy
noncomputable def oB {Ω β : Type} (f : Ω → PMF (Option β)) : Option Ω → PMF (Option β)
  | none => PMF.pure none
  | some s => f s
noncomputable def runS {Ω : Type} : List (Step Ω) → Ω → PMF (Option Ω)
  | [], s => PMF.pure (some s)
  | f :: l, s => (f s).bind (oB (runS l))
theorem runS_nil {Ω : Type} (s : Ω) : runS [] s = PMF.pure (some s) := rfl
theorem runS_cons {Ω : Type} (f : Step Ω) (l : List (Step Ω)) (s : Ω) :
    runS (f :: l) s = (f s).bind (oB (runS l)) := rfl
theorem oB_bind {Ω β γ : Type} (f : Ω → PMF (Option β)) (g : β → PMF (Option γ)) (o : Option Ω) :
    (oB f o).bind (oB g) = oB (fun s => (f s).bind (oB g)) o := by
  rcases o with _ | s
  · simp only [oB, PMF.pure_bind]
  · rfl
theorem runS_append {Ω : Type} (l₁ l₂ : List (Step Ω)) (s : Ω) :
    runS (l₁ ++ l₂) s = (runS l₁ s).bind (oB (runS l₂)) := by
  induction l₁ generalizing s with
  | nil => simp only [List.nil_append, runS_nil, PMF.pure_bind, oB]
  | cons f l ih =>
    simp only [List.cons_append, runS_cons, PMF.bind_bind]
    congr 1; funext o
    rw [oB_bind]
    rcases o with _ | s'
    · rfl
    · exact ih s'
theorem split {Ω : Type} (pre life post : List (Step Ω)) (s : Ω) :
    runS (pre ++ life ++ post) s =
      (runS pre s).bind (oB fun p => (runS life p).bind (oB (runS post))) := by
  rw [runS_append, runS_append, PMF.bind_bind]
  congr 1; funext o
  rw [oB_bind]
end Headline.WSys
end
section
set_option autoImplicit false
namespace Headline.WOram
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys
variable {w K m₁ m₂ : ℕ}
@[simp] theorem rsA_extA {n : ℕ} (I : Fin n → Elem w) : rsA n (extA I) = I := by
  funext j; simp [rsA, extA, j.2]
def Ev.off {Lab : Type} (X : ℕ) : Ev Lab → Prop
  | .bld i => i ≠ X
  | .lk i => i ≠ X
  | .ext i => i ≠ X
  | _ => True
def Ev.tok {Lab : Type} (k : ℕ) : Ev Lab → Prop
  | .ext i => k < i
  | _ => True
def Ev.isX {Lab : Type} (X : ℕ) : Ev Lab → Bool
  | .bld i => decide (i = X)
  | .lk i => decide (i = X)
  | .ext i => decide (i = X)
  | _ => false
section steps
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem runF_append (l₁ l₂ : List (Ev P.Lab)) (ω : P.St) :
    runF P k O (l₁ ++ l₂) ω = (runF P k O l₁ ω).bind (runF P k O l₂) := by
  induction l₁ generalizing ω with
  | nil => simp only [List.nil_append, runF, PMF.pure_bind]
  | cons e l ih =>
    simp only [List.cons_append, runF, PMF.bind_bind]
    congr 1; funext ω'; exact ih ω'
end steps
section dead
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem supp_some {α β : Type} {μ : PMF α} {f : α → Option β} {b : β}
    (h : some b ∈ (μ.map f).support) : ∃ a, f a = some b := by
  rw [PMF.support_map] at h; obtain ⟨a, -, ha⟩ := h; exact ⟨a, ha⟩
theorem stepN_dead (e : Ev P.Lab) (ω : P.St) :
    ∀ ω', some ω' ∈ (stepN P k O e ω).support → ω'.dead = ω.dead := by
  intro ω' h
  cases e with
  | env l => obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
  | mrg i => obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
  | bld i =>
    simp only [stepN, bldS] at h
    split_ifs at h
    · obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
    · obtain ⟨o, ho⟩ := supp_some h
      rcases o with _ | ⟨r1, mem1, tb⟩
      · cases ho
      · cases ho; rfl
  | lk i =>
    simp only [stepN, lkS] at h
    split_ifs at h
    · split at h <;> (rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl)
    · split at h
      · obtain ⟨o, ho⟩ := supp_some h
        rcases o with _ | ⟨r', mem', tr⟩
        · cases ho
        · cases ho; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
  | ext i =>
    simp only [stepN, extS] at h
    split_ifs at h
    · split at h
      · simp only [extI, PMF.mem_support_bind_iff] at h
        obtain ⟨f, -, σ₁, -, σ₂, -, h⟩ := h
        obtain ⟨σ, hσ⟩ := supp_some h; cases hσ; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
    · split at h
      · obtain ⟨o, ho⟩ := supp_some h
        rcases o with _ | ⟨_, mem3, te⟩
        · cases ho
        · cases ho; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
theorem stepF_dead (e : Ev P.Lab) (ω : P.St) (hd : ω.dead = true) :
    ∀ ω' ∈ (stepF P k O e ω).support, ω'.dead = true := by
  intro ω' h
  rw [stepF, PMF.support_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  rcases o with _ | ω''
  · rfl
  · show ω''.dead = true
    rw [stepN_dead P k O e ω ω'' ho, hd]
theorem runF_dead (l : List (Ev P.Lab)) (ω : P.St) (hd : ω.dead = true) :
    ∀ ω' ∈ (runF P k O l ω).support, ω'.dead = true := by
  induction l generalizing ω with
  | nil => intro ω' h; rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact hd
  | cons e l ih =>
    intro ω' h
    rw [runF, PMF.mem_support_bind_iff] at h
    obtain ⟨ω'', h1, h2⟩ := h
    exact ih ω'' (stepF_dead P k O e ω hd ω'' h1) ω' h2
end dead
section frame
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem mkX_sl {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).sl i = ω.sl i := Function.update_of_ne h _ _
theorem mkX_gl {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).gl i = ω.gl i := Function.update_of_ne h _ _
theorem gq_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    gq P i (mkX P X ω L s) = gq P i ω := by
  simp only [gq, mkX_gl P h]; rfl
theorem bldI_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (Lt : List Trace) : bldI P i (mkX P X ω L s) Lt = mkX P X (bldI P i ω Lt) L s := by
  simp only [bldI, mkX, Function.update_comm (Ne.symm h)]
theorem bldR_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (r1 : Regs w K) (mem1 : Mem w) (tb : Trace) :
    bldR P i (mkX P X ω L s) r1 mem1 tb = mkX P X (bldR P i ω r1 mem1 tb) L s := by
  simp only [bldR, mkX, Function.update_comm (Ne.symm h)]
theorem lkR_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (x : XSt w K m₁ m₂) (r' : Regs w K) (mem' : Mem w) (tr : Trace) :
    lkR P i (mkX P X ω L s) x r' mem' tr = mkX P X (lkR P i ω x r' mem' tr) L s := by
  rw [lkR, gq_mkX P h, mkX_gl P h]
  simp only [lkR, mkX, Function.update_comm (Ne.symm h)]
theorem lkI_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (I : ℕ → Elem w) (Lt : List Trace) (hh : LHist w) (Q : List (Option (Word w))) :
    lkI P i (mkX P X ω L s) I Lt hh Q = mkX P X (lkI P i ω I Lt hh Q) L s := by
  rw [lkI, gq_mkX P h, mkX_gl P h]
  simp only [lkI, mkX, Function.update_comm (Ne.symm h)]
theorem finW_mkX {X i : ℕ} (h : i ≠ X) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂)
    (z : OutcomeX w (P.n i) m₁ m₂) : finW P i (mkX P X ω L s) z = mkX P X (finW P i ω z) L s := by
  rw [finW, mkX_gl P h]
  simp only [finW, mkX, Function.update_comm (Ne.symm h)]
theorem stepN_frame (X : ℕ) (e : Ev P.Lab) (he : e.off X) (ω : P.St) (L : List (Option (Word w)))
    (s : Slot w K m₁ m₂) :
    stepN P k O e (mkX P X ω L s) = (stepN P k O e ω).map (Option.map fun ω' => mkX P X ω' L s) := by
  cases e with
  | env l => simp only [stepN, PMF.map_comp]; rfl
  | mrg i => simp only [stepN, PMF.map_comp]; rfl
  | bld i =>
    have h : i ≠ X := he
    simp only [stepN, bldS]
    split_ifs
    · rw [PMF.map_comp]; congr 1; funext Lt
      simp only [Function.comp, Option.map_some, bldI_mkX P h]
    · rw [PMF.map_comp]
      show _ = PMF.map _ (Machine.run (P.M i) O (P.fu i) _ (loadArr (rsA (P.n i) ((mkX P X ω L s).inp i))))
      congr 1; funext o
      rcases o with _ | ⟨r1, mem1, tb⟩
      · rfl
      · simp only [Function.comp, Option.map_some, bldR_mkX P h]
  | lk i =>
    have h : i ≠ X := he
    simp only [stepN, lkS, mkX_sl P h, gq_mkX P h]
    split_ifs
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩ <;>
        simp only [PMF.pure_map, Option.map_some, lkI_mkX P h]
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.map_comp]
        congr 1; funext o
        rcases o with _ | ⟨r', mem', tr⟩
        · rfl
        · simp only [Function.comp, Option.map_some, lkR_mkX P h]
      · simp only [PMF.pure_map, Option.map_some]
  | ext i =>
    have h : i ≠ X := he
    simp only [stepN, extS, mkX_sl P h]
    split_ifs
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [extI, PMF.map_bind, PMF.map_comp]
        congr 1; funext f; congr 1; funext σ₁; congr 1; funext σ₂; congr 1; funext σ
        simp only [Function.comp, Option.map_some, finW_mkX P h]
    · rcases hs : ω.sl i with _ | x | ⟨I, Lt, hh, Q⟩
      · simp only [PMF.pure_map, Option.map_some]
      · simp only [PMF.map_comp]
        congr 1; funext o
        rcases o with _ | ⟨_, mem3, te⟩
        · rfl
        · simp only [Function.comp, Option.map_some, finW_mkX P h]
      · simp only [PMF.pure_map, Option.map_some]
theorem stepF_frame (X : ℕ) (e : Ev P.Lab) (he : e.off X) (ω : P.St) (L : List (Option (Word w)))
    (s : Slot w K m₁ m₂) :
    stepF P k O e (mkX P X ω L s) = (stepF P k O e ω).map fun ω' => mkX P X ω' L s := by
  rw [stepF, stepN_frame P k O X e he, stepF, PMF.map_comp, PMF.map_comp]
  congr 1; funext o
  rcases o with _ | ω' <;> rfl
end frame
section tape
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem map_const' {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const _ _
theorem stepF_tape (e : Ev P.Lab) (he : e.tok k) (ω : P.St) :
    stepF P k O e ω = (evν P e).map (evg P k O e ω) := by
  cases e with
  | env l => simp only [stepF, stepN, evν, evg, PMF.map_comp]; rfl
  | mrg i => simp only [stepF, stepN, evν, evg, PMF.map_comp]; rfl
  | bld i =>
    simp only [stepF, stepN, bldS, evν, evg]
    split_ifs with hk
    · rw [PMF.map_comp, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def, map_const']
      rw [← PMF.bind_pure_comp]; rfl
    · rw [PMF.map_comp, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      rw [PMF.bind_const, Tape.run_tape, PMF.map_comp]
      congr 1; funext t
      simp only [Function.comp]
      split <;> rfl
  | lk i =>
    simp only [stepF, stepN, lkS, evν, evg]
    split_ifs with hk
    · rcases hs : ω.sl i with _ | x | ⟨I, L, h, Q⟩ <;>
        simp only [PMF.pure_map, Option.getD_some, map_const']
    · rcases hs : ω.sl i with _ | x | ⟨I, L, h, Q⟩
      · simp only [PMF.pure_map, Option.getD_some, map_const']
      · simp only
        rw [Tape.run_tape, PMF.map_comp, PMF.map_comp]
        congr 1; funext t
        simp only [Function.comp]
        split <;> rfl
      · simp only [PMF.pure_map, Option.getD_some, map_const']
  | ext i =>
    have hk : ¬ i ≤ k := by have : k < i := he; omega
    simp only [stepF, stepN, extS, evν, evg, if_neg hk]
    rcases hs : ω.sl i with _ | x | ⟨I, L, h, Q⟩
    · simp only [PMF.pure_map, Option.getD_some, map_const']
    · simp only
      rw [Tape.run_tape, PMF.map_comp, PMF.map_comp]
      congr 1; funext t
      simp only [Function.comp]
      split <;> rfl
    · simp only [PMF.pure_map, Option.getD_some, map_const']
@[reducible] def segU : List (Ev P.Lab) → Type
  | [] => Unit
  | e :: l => evU P e × segU l
noncomputable def segν : (l : List (Ev P.Lab)) → PMF (segU P l)
  | [] => PMF.pure ()
  | e :: l => (evν P e).bind fun u => (segν l).map fun v => (u, v)
noncomputable def segg : (l : List (Ev P.Lab)) → P.St → segU P l → P.St
  | [] => fun ω _ => ω
  | e :: l => fun ω z => segg l (evg P k O e ω z.1) z.2
theorem runF_tape (l : List (Ev P.Lab)) (hl : ∀ e ∈ l, e.tok k) (ω : P.St) :
    runF P k O l ω = (segν P l).map (segg P k O l ω) := by
  induction l generalizing ω with
  | nil => simp only [runF, segν, PMF.pure_map, segg]
  | cons e l ih =>
    simp only [runF, segν, segg]
    rw [stepF_tape P k O e (hl e (List.mem_cons_self ..)), PMF.bind_map, PMF.map_bind]
    congr 1; funext u
    simp only [Function.comp]
    rw [ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he')), PMF.map_comp]
    rfl
end tape
section life
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem mkX_sl_self (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).sl X = s := Function.update_self _ _ _
theorem mkX_gl_self (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) :
    (mkX P X ω L s).gl X = L := Function.update_self _ _ _
end life
end Headline.WOram
end
section
set_option autoImplicit false
namespace Headline.WSched
open OblivRAM OblivRAMLib Headline.WOram Headline.WHyb Headline.HSched
section alive
variable (K : ℕ)
theorem alive_iff (b r : ℕ) :
    aliveB K b r = true ↔ fullR K r (tgt K b) = true ∧ bt K r (tgt K b) = b := by
  simp [aliveB]
end alive
section filt
variable {Lab : Type} {P0 K : ℕ} (G : Glue Lab) (T : ℕ)
theorem envs_filter (X : ℕ) (l : List Lab) : (envs l).filter (Ev.isX X) = [] := by
  simp [envs, List.filter_map, Function.comp_def, Ev.isX]
theorem flatMap_single {β : Type} (t : ℕ) (L : List β) :
    ∀ n, (List.range n).flatMap (fun i => if i = t then L else []) = if t < n then L else []
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_single t L n]
    by_cases h : t < n
    · simp [h, show t < n + 1 by omega, show n ≠ t by omega]
    · by_cases h' : t = n
      · subst h'; simp
      · simp [h, show ¬ t < n + 1 by omega, show n ≠ t by omega]
theorem filt_lks (hK : 0 < K) (X c : ℕ) :
    (lks P0 K G T c).filter (Ev.isX X) =
      if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else [] := by
  unfold lks
  rw [List.filter_flatMap]
  rw [List.flatMap_congr (g := fun i => if i = tgt K X then
      (if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) else []) ?_]
  · rw [flatMap_single, if_pos (tgt_lt hK X)]
  · intro i _
    simp only [lvl, List.filter_append, envs_filter, List.nil_append]
    by_cases hf : fullR K (c / P0) i = true
    · rw [if_pos hf]
      by_cases hb : bt K (c / P0) i = X
      · have ht : tgt K X = i := by rw [← hb]; exact (fullR_bt K _ i hf).2.1
        have ha : aliveB K X (c / P0) = true := by rw [alive_iff, ht]; exact ⟨hf, hb⟩
        rw [if_pos ht.symm, if_pos ha, hb]
        simp [Ev.isX, extIf]
      · rw [List.filter_cons]
        have h1 : (Ev.lk (bt K (c / P0) i) : Ev Lab).isX X = false := by simp [Ev.isX, hb]
        have h2 : (extIf P0 K T c (bt K (c / P0) i) : List (Ev Lab)).filter (Ev.isX X) = [] := by
          unfold extIf; split_ifs <;> simp [Ev.isX, hb]
        rw [if_neg (by simp [h1]), h2]
        split_ifs with hi ha
        · subst hi; exact absurd ((alive_iff K X _).1 ha).2 hb
        · rfl
        · rfl
    · rw [if_neg hf]
      split_ifs with hi ha
      · subst hi; exact absurd ((alive_iff K X _).1 ha).1 hf
      · rfl
      · rfl
theorem filt_rbd (X c : ℕ) :
    (rbd P0 G T c).filter (Ev.isX X) =
      if due P0 (c + 1) = true ∧ (c + 1) / P0 = X then
        Ev.bld X :: (if c + 1 = T then [Ev.ext X] else []) else [] := by
  unfold rbd
  by_cases hd : due P0 (c + 1) = true
  · rw [if_pos hd]
    by_cases hq : (c + 1) / P0 = X
    · rw [if_pos (show due P0 (c + 1) = true ∧ (c + 1) / P0 = X from ⟨hd, hq⟩)]
      subst hq
      by_cases hT : c + 1 = T
      · rw [if_pos hT]; simp [envs_filter, Ev.isX]
      · rw [if_neg hT]; simp [envs_filter, Ev.isX]
    · rw [if_neg (show ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) from fun h => hq h.2)]
      by_cases hT : c + 1 = T
      · rw [if_pos hT]; simp [envs_filter, Ev.isX, hq]
      · rw [if_neg hT]; simp [envs_filter, Ev.isX, hq]
  · rw [if_neg hd, if_neg (show ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) from fun h => hd h.1)]; rfl
theorem filt_acc (hK : 0 < K) (X c : ℕ) :
    (acc P0 K G T c).filter (Ev.isX X) =
      (if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) ++
      (if due P0 (c + 1) = true ∧ (c + 1) / P0 = X then
        Ev.bld X :: (if c + 1 = T then [Ev.ext X] else []) else []) := by
  simp only [acc, List.filter_append, envs_filter, filt_lks G T hK, filt_rbd G T, List.nil_append,
    List.append_nil]
theorem flatMap_nil' {α β : Type} (l : List α) (f : α → List β) (h : ∀ a ∈ l, f a = []) :
    l.flatMap f = [] := by
  rw [List.flatMap_congr h]; simp
theorem rbd_none (_hP : 0 < P0) {X c : ℕ} (hc : c + 1 ≠ X * P0) :
    ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) := by
  rintro ⟨hd, hq⟩
  simp only [due, decide_eq_true_eq] at hd
  apply hc
  rw [← hq]
  exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd.2)).symm
end filt
end Headline.WSched
end
section
set_option autoImplicit false
namespace Headline.WSim
open OblivRAM Headline.WOram Headline.WIdeal Headline.PRun Headline.PForm Headline.PProc
variable {w K m₁ m₂ : ℕ}
section flag
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem stepN_flag (e : Ev P.Lab) (ω : P.St) (hf : ω.flag = true) :
    ∀ o ∈ (stepN P k O e ω).support, ∀ ω', o = some ω' → ω'.flag = true := by
  intro o ho ω' hω'
  subst hω'
  cases e with
  | env l =>
    simp only [stepN, PMF.support_map, Set.mem_image] at ho
    obtain ⟨u, -, hu⟩ := ho
    cases hu; exact hf
  | mrg i =>
    simp only [stepN, PMF.support_map, Set.mem_image] at ho
    obtain ⟨u, -, hu⟩ := ho
    cases hu; simp [setInp, hf]
  | bld i =>
    simp only [stepN, bldS] at ho
    split_ifs at ho
    · simp only [PMF.support_map, Set.mem_image] at ho
      obtain ⟨L, -, hL⟩ := ho
      cases hL; exact hf
    · simp only [PMF.support_map, Set.mem_image] at ho
      obtain ⟨z, -, hz⟩ := ho
      rcases z with _ | ⟨r1, mem1, tb⟩
      · cases hz
      · cases hz; exact hf
  | lk i =>
    simp only [stepN, lkS] at ho
    split_ifs at ho
    · split at ho
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
    · split at ho
      · simp only [PMF.support_map, Set.mem_image] at ho
        obtain ⟨z, -, hz⟩ := ho
        rcases z with _ | ⟨r', mem', tr⟩
        · cases hz
        · cases hz; exact hf
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
  | ext i =>
    simp only [stepN, extS] at ho
    split_ifs at ho
    · split at ho
      · simp only [extI, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho
        obtain ⟨_, -, _, -, _, -, _, -, hz⟩ := ho
        cases hz; simp [finW, hf]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
    · split at ho
      · simp only [PMF.support_map, Set.mem_image] at ho
        obtain ⟨z, -, hz⟩ := ho
        rcases z with _ | ⟨_, mem3, te⟩
        · cases hz
        · cases hz; simp [finW, hf]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
theorem stepF_flag (e : Ev P.Lab) (ω : P.St) (hf : ω.flag = true) :
    ∀ ω' ∈ (stepF P k O e ω).support, ω'.flag = true := by
  intro ω' h
  rw [stepF, PMF.support_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  rcases o with _ | ω''
  · exact hf
  · exact stepN_flag P k O e ω hf _ ho ω'' rfl
theorem runF_flag (l : List (Ev P.Lab)) (ω : P.St) (hf : ω.flag = true) :
    ∀ ω' ∈ (runF P k O l ω).support, ω'.flag = true := by
  induction l generalizing ω with
  | nil => intro ω' h; rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact hf
  | cons e l ih =>
    intro ω' h
    rw [runF, PMF.mem_support_bind_iff] at h
    obtain ⟨ω1, h1, h2⟩ := h
    exact ih ω1 (stepF_flag P k O e ω hf ω1 h1) ω' h2
end flag
end Headline.WSim
end
section
set_option autoImplicit false
namespace Headline.WIdealD
open OblivRAM Headline.Dict Headline.PExec Headline.PProc Headline.PForm Headline.WIdeal Headline.DOpP Headline.Regmap Headline.DOp Headline.GCall Headline.PCorr CombX.Call
variable {w : ℕ}
section gen
variable {σ : Type} (NP : ℕ) (hNP : 0 < NP)
theorem ievl_append_full (q : List (PIns σ w)) : ∀ (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w)
    (S : ℕ → Trace) (i : ℕ),
    ievl NP hNP (p ++ q) s D S i =
      ((ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).1,
       (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.1,
       (ievl NP hNP p s D S i).2.2.1 ++
         (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.2.1,
       (ievl NP hNP p s D S i).2.2.2 ++
         (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.2.2) := by
  intro p
  induction p with
  | nil => intro s D S i; simp [ievl, cntQ]
  | cons ins p ih =>
    intro s D S i
    cases ins with
    | up u => simp only [List.cons_append, ievl, cntQ]; exact ih _ D S i
    | acc a u =>
      simp only [List.cons_append, ievl, cntQ]
      rw [ih, show i + (cntQ p + 1) = i + 1 + cntQ p by omega]
theorem ievl_up (u : σ → σ) (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl NP hNP (PIns.up u :: p) s D S i = ievl NP hNP p (u s) D S i := rfl
theorem ievl_nil (s : σ) (D : Fin NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl NP hNP ([] : List (PIns σ w)) s D S i = (s, D, [], []) := rfl
end gen
section dprog
variable (NP : ℕ) (hNP : 0 < NP)
theorem toReq_addr' (q : LReq w) (hq : q.2.1 < NP) : (toReq NP hNP q).addr = ⟨q.2.1, hq⟩ := by
  apply Fin.ext
  show q.2.1 % NP = q.2.1
  exact Nat.mod_eq_of_lt hq
theorem ievl_liftD (S : ℕ → Trace) : ∀ (p : List (LIns (DS w) w)) (a : Option (Regs w 1021 × Mem w × Trace))
    (s : DS w) (b : Hist w) (D : Fin NP → Word w) (m : Mem w) (i : ℕ),
    (∀ j : Fin NP, D j = m j) → AddrRun NP p s m →
    (ievl NP hNP (p.map liftD) (a, s, b) D S i).1 = (a, (lexec p s m).1, b ++ seg S p s m i) ∧
    (∀ j : Fin NP, (ievl NP hNP (p.map liftD) (a, s, b) D S i).2.1 j = (lexec p s m).2.1 j) ∧
    (ievl NP hNP (p.map liftD) (a, s, b) D S i).2.2.1 = seg S p s m i ∧
    (ievl NP hNP (p.map liftD) (a, s, b) D S i).2.2.2 = (lexec p s m).2.2 := by
  intro p
  induction p with
  | nil => intro a s b D m i hD _; exact ⟨by simp [ievl, lexec, seg], hD, rfl, rfl⟩
  | cons ins p ih =>
    intro a s b D m i hD hA
    cases ins with
    | up u =>
      have hA' : AddrRun NP p (u s) m := fun q hq => hA q (by simpa [lexec] using hq)
      exact ih a (u s) b D m i hD hA'
    | rd ad u =>
      have h0 : ad s < NP := hA (false, ad s, Word.zero w) (by simp [lexec])
      have hA' : AddrRun NP p (u s (m (ad s))) m := fun q hq => hA q (by simp [lexec, hq])
      have hv : D (toReq NP hNP (false, ad s, Word.zero w)).addr = m (ad s) := by
        rw [toReq_addr' NP hNP _ h0]; exact hD _
      have hiD : iD NP (toReq NP hNP (false, ad s, Word.zero w)) D = D := rfl
      have e := ih a (u s (m (ad s))) (b ++ [(m (ad s), S i)]) D m (i + 1) hD hA'
      simp only [List.map_cons, liftD, ievl, hv, hiD]
      refine ⟨?_, e.2.1, ?_, ?_⟩
      · rw [e.1]; simp [lexec, seg]
      · rw [e.2.2.1]; rfl
      · rw [e.2.2.2]; rfl
    | wr ad v u =>
      have h0 : ad s < NP := hA (true, ad s, v s) (by simp [lexec])
      have hA' : AddrRun NP p (u s) (Function.update m (ad s) (v s)) := fun q hq =>
        hA q (by simp [lexec, hq])
      have hv : D (toReq NP hNP (true, ad s, v s)).addr = m (ad s) := by
        rw [toReq_addr' NP hNP _ h0]; exact hD _
      have hD' : ∀ j : Fin NP, iD NP (toReq NP hNP (true, ad s, v s)) D j =
          Function.update m (ad s) (v s) j := by
        intro j
        have e1 : iD NP (toReq NP hNP (true, ad s, v s)) D = Function.update D ⟨ad s, h0⟩ (v s) := by
          unfold iD; rw [toReq_addr' NP hNP (true, ad s, v s) h0]; rfl
        rw [e1]
        by_cases hj : (j : ℕ) = ad s
        · have : j = ⟨ad s, h0⟩ := Fin.ext hj
          subst this; simp
        · rw [Function.update_of_ne (fun h => hj (by rw [h])), Function.update_of_ne hj]
          exact hD j
      have e := ih a (u s) (b ++ [(m (ad s), S i)]) (iD NP (toReq NP hNP (true, ad s, v s)) D)
        (Function.update m (ad s) (v s)) (i + 1) hD' hA'
      simp only [List.map_cons, liftD, ievl, hv]
      refine ⟨?_, e.2.1, ?_, ?_⟩
      · rw [e.1]; simp [lexec, seg]
      · rw [e.2.2.1]; rfl
      · rw [e.2.2.2]; rfl
theorem trs_seg (S : ℕ → Trace) : ∀ (p : List (LIns (DS w) w)) (s : DS w) (m : Mem w) (i : ℕ),
    trs (seg S p s m i) = ((List.range (Dict.cnt p)).map fun k => S (i + k)).flatten := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons ins p ih =>
    intro s m i
    cases ins with
    | up u => exact ih _ _ _
    | rd ad u =>
      simp only [seg, trs, List.map_cons, List.flatten_cons, Dict.cnt, List.range_succ_eq_map,
        List.map_map]
      have := ih (u s (m (ad s))) m (i + 1)
      simp only [trs] at this
      rw [this]
      simp only [Nat.add_zero, Function.comp_def]
      congr 2
      exact List.map_congr_left fun k _ => by congr 1; omega
    | wr ad v u =>
      simp only [seg, trs, List.map_cons, List.flatten_cons, Dict.cnt, List.range_succ_eq_map,
        List.map_map]
      have := ih (u s) (Function.update m (ad s) (v s)) (i + 1)
      simp only [trs] at this
      rw [this]
      simp only [Nat.add_zero, Function.comp_def]
      congr 2
      exact List.map_congr_left fun k _ => by congr 1; omega
variable (bP SpP : ℕ)
theorem ievl_dopProg (S : ℕ → Trace) (p : List (LIns (DS w) w)) (C : ℕ) (x : CS w) (D : Fin NP → Word w)
    (m : Mem w) (i : ℕ) (hD : ∀ j : Fin NP, D j = m j) (hA : AddrRun NP p (startU x).2.1 m) :
    (ievl NP hNP (dopProg bP SpP p C) x D S i).1 =
      finD bP SpP p C (x.1, (lexec p (startU x).2.1 m).1, seg S p (startU x).2.1 m i) ∧
    (∀ j : Fin NP, (ievl NP hNP (dopProg bP SpP p C) x D S i).2.1 j = (lexec p (startU x).2.1 m).2.1 j) ∧
    (ievl NP hNP (dopProg bP SpP p C) x D S i).2.2.1 = seg S p (startU x).2.1 m i ∧
    (ievl NP hNP (dopProg bP SpP p C) x D S i).2.2.2 = (lexec p (startU x).2.1 m).2.2 := by
  have e := ievl_liftD NP hNP S p (startU x).1 (startU x).2.1 [] D m i hD hA
  simp only [dopProg, ievl_up]
  rw [ievl_append_full]
  have hs : startU x = ((startU x).1, (startU x).2.1, []) := rfl
  rw [hs, e.1]
  simp only [ievl, List.nil_append, List.append_nil]
  exact ⟨rfl, e.2.1, e.2.2.1, e.2.2.2⟩
theorem finD_ok (p : List (LIns (DS w) w)) (C : ℕ) (rh : Regs w 1021) (mh : Mem w) (t : Trace)
    (s : DS w) (hs : Hist w) (hg : gok SpP C (gcnt rh) hs = true) :
    finD bP SpP p C (some (rh, mh, t), s, hs) = (some (dctl p rh hs, mh, t ++ relT bP (trs hs)), s, hs) := by
  simp only [finD, if_pos hg]
theorem getDS_dctl_seg (hw : 1 ≤ w) (S : ℕ → Trace) (p : List (LIns (DS w) w)) (rh : Regs w 1021)
    (m : Mem w) (i : ℕ) (hB : AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) p (getDS rh)) :
    getDS (dctl p rh (seg S p (getDS rh) m i)) = (lexec p (getDS rh) m).1 := by
  rw [Flat.getDS_dctl hw p rh _ hB]
  have := aexec_seg S p (getDS rh) m i []
  rw [List.append_nil] at this
  rw [this]
end dprog
end Headline.WIdealD
end
section
set_option autoImplicit false
namespace Headline.WSeg
open OblivRAM Headline.WOram Headline.WIdeal Headline.WSim Headline.PRun Headline.PForm Headline.PProc Headline.WIdealD
variable {w K m₁ m₂ : ℕ}
section cfg
variable (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
theorem cstep_append (p q : List (PIns (MS w) w)) (x : CSt w NP) :
    cstep NP hNP S (p ++ q) x = cstep NP hNP S q (cstep NP hNP S p x) := by
  simp only [cstep]
  rw [ievl_append_full, cntQ_append, Nat.add_assoc]
theorem cstep_nil (x : CSt w NP) : cstep NP hNP S [] x = x := by
  simp [cstep, ievl, cntQ]
theorem cstep_up (u : MS w → MS w) (p : List (PIns (MS w) w)) (x : CSt w NP) :
    cstep NP hNP S (PIns.up u :: p) x = cstep NP hNP S p (u x.1, x.2.1, x.2.2) := by
  simp only [cstep, ievl_up, cntQ]
theorem cacc_eq {V : ℕ → Type} (prog : ∀ c, V c → List (PIns (CS w) w)) {NL : ℕ}
    (A : Adversary w NL) (c : ℕ) (a : V c) (x : CSt w NP) :
    cacc NP hNP prog A S c a x =
      cstep NP hNP S (PIns.up (reqU A) :: ((prog c a).map liftH ++ [PIns.up (endU c)])) x := by
  rw [cstep_up, cstep_append]
  simp only [cstep, cacc, ievl, cntQ, cntQ_liftH, Nat.add_zero]
end cfg
section seg
variable (P : WPar w K m₁ m₂) (O : Oracle w) (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
def SegSim {V : Type} (lw : List (Ev P.Lab)) (ν : PMF V) (prog : V → List (PIns (MS w) w))
    (R R' : P.St → CSt w NP → Prop) : Prop :=
  ∀ ω x, R ω x → ¬ Bad P ω → ∀ {β γ : Type} (f : P.St → PMF β) (g : CSt w NP → PMF γ) (b : β) (c : γ),
    (∀ ω' x', R' ω' x' → ¬ Bad P ω' → f ω' b ≤ g x' c) → (∀ ω', Bad P ω' → f ω' b = 0) →
      ((runF P 0 O lw ω).bind f) b ≤ (ν.bind fun v => g (cstep NP hNP S (prog v) x)) c
theorem bad_runF (l : List (Ev P.Lab)) (ω : P.St) (hb : Bad P ω) :
    ∀ ω' ∈ (runF P 0 O l ω).support, Bad P ω' := by
  intro ω' h
  rcases hb with hd | hf
  · exact Or.inl (runF_dead P 0 O l ω hd ω' h)
  · exact Or.inr (runF_flag P 0 O l ω hf ω' h)
end seg
section step
variable (P : WPar w K m₁ m₂) (O : Oracle w) (NP : ℕ) (hNP : 0 < NP) {V : ℕ → Type}
  (ν : ∀ c, PMF (V c)) (prog : ∀ c, V c → List (PIns (CS w) w)) {NL : ℕ} (A : Adversary w NL)
  (S : ℕ → Trace) (accW : ℕ → List (Ev P.Lab)) (Rel : ℕ → P.St → CSt w NP → Prop)
theorem stepRel_of_seg (c : ℕ)
    (h : SegSim P O NP hNP S (accW c) (ν c)
      (fun a => PIns.up (reqU A) :: ((prog c a).map liftH ++ [PIns.up (endU c)])) (Rel c) (Rel (c + 1))) :
    StepRel P O NP hNP ν prog A S accW Rel c := by
  intro ω x hR hb f g hh hfg hbad
  have e : ∀ a, g (cacc NP hNP prog A S c a x) =
      g (cstep NP hNP S (PIns.up (reqU A) :: ((prog c a).map liftH ++ [PIns.up (endU c)])) x) :=
    fun a => by rw [cacc_eq]
  simp_rw [e]
  exact h ω x hR hb f g (some (hh, false)) (some hh) hfg hbad
end step
end Headline.WSeg
end
section
set_option autoImplicit false
namespace Headline.WAccF
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall Headline.Access Headline.PRun Headline.WOram Headline.WIdeal Headline.WSim Headline.WSeg Headline.WSched
variable {w K m₁ m₂ : ℕ}
section loop
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
noncomputable abbrev chainD (n : ℕ) :=
  PFormD.chain a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (I3 c) (sLev a O hw fC hLw hcC c) .spl (qi_I3 a c _)
    (pfD_sLev a O hw fP fC hLw hcC c hlay) n
end loop
section acc
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
  (hdue : a.due (c + 1) = false)
noncomputable def preA : List (PIns (CS w) w) :=
  [PIns.up (detU fun r m => (entU r, m, []))] ++
    (dopProg a.baseP a.SpP (a.pL c) (a.CP c) ++
      ([PIns.up (detU fun r m => (lkU r, m, []))] ++
        [PIns.up (detU fun r m => (spU (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))]))
noncomputable def postB : List (PIns (CS w) w) :=
  [PIns.up (detU fun r m => (lvU a r, m, []))] ++
    ([PIns.up (detU fun r m => (riU (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))] ++
      (dopProg a.baseP a.SpP (a.pI c) (a.CP c) ++
        ([PIns.up (detU fun r m => (finU r, m, []))] ++
          ([PIns.up (detU fun r m => (dueU a r, m, []))] ++ [PIns.up (detU fun r m => (ansU r, m, []))]))))
noncomputable def cp {α β : Type} (μ : PMF α) (ν : PMF β) : PMF (α × β) := μ.bind fun a => ν.map fun b => (a, b)
theorem cp_pure_left {α β : Type} (x : α) (ν : PMF β) : cp (PMF.pure x) ν = ν.map fun b => (x, b) := by
  simp only [cp, PMF.pure_bind]
theorem cp_pure_right {α β : Type} (μ : PMF α) (y : β) : cp μ (PMF.pure y) = μ.map fun a => (a, y) := by
  simp only [cp, PMF.pure_map]; rfl
end acc
end Headline.WAccF
end
section
set_option autoImplicit false
namespace Headline.WDoom
open OblivRAM OblivHT OblivHT2 Headline.WOram Headline.WSim Headline.WSeg Headline.WIdeal Headline.PProc Headline.PRun
variable {w K m₁ m₂ : ℕ}
section doom
variable (P : WPar w K m₁ m₂) (O : Oracle w)
theorem doom_append (l₁ l₂ : List (Ev P.Lab)) (ω : P.St) :
    Doom P O (l₁ ++ l₂) ω ↔ ∀ ω' ∈ (runF P 0 O l₁ ω).support, Doom P O l₂ ω' := by
  simp only [Doom, runF_append, PMF.mem_support_bind_iff]
  constructor
  · intro h ω' h1 ω'' h2; exact h ω'' ⟨ω', h1, h2⟩
  · rintro h ω'' ⟨ω', h1, h2⟩; exact h ω' h1 ω'' h2
theorem bad_doom (l : List (Ev P.Lab)) (ω : P.St) (hb : Bad P ω) : Doom P O l ω :=
  bad_runF P O l ω hb
variable (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
theorem SegSim.or_doom {V : Type} (lw l : List (Ev P.Lab)) (ν : PMF V) (prog : V → List (PIns (MS w) w))
    (G R' : P.St → CSt w NP → Prop) (h : SegSim P O NP hNP S lw ν prog G R')
    (hR' : ∀ ω x, Doom P O l ω → R' ω x) :
    SegSim P O NP hNP S lw ν prog (fun ω x => Doom P O (lw ++ l) ω ∨ G ω x) R' := by
  intro ω x hR hb β γ f g b c hfg hbad
  rcases hR with hd | hg
  ·
    have hd' := (doom_append P O lw l ω).1 hd
    have key : ∀ ω' ∈ (runF P 0 O lw ω).support, ∀ v, f ω' b ≤ g (cstep NP hNP S (prog v) x) c := by
      intro ω' h' v
      by_cases hb' : Bad P ω'
      · rw [hbad ω' hb']; exact zero_le
      · exact hfg ω' _ (hR' ω' _ (hd' ω' h')) hb'
    rw [PMF.bind_apply, PMF.bind_apply]
    calc ∑' ω', (runF P 0 O lw ω) ω' * f ω' b
        ≤ ∑' ω', (runF P 0 O lw ω) ω' * ⨅ v ∈ ν.support, g (cstep NP hNP S (prog v) x) c := by
          refine ENNReal.tsum_le_tsum fun ω' => ?_
          by_cases h' : ω' ∈ (runF P 0 O lw ω).support
          · gcongr; exact le_iInf₂ fun v _ => key ω' h' v
          · rw [PMF.apply_eq_zero_iff _ _ |>.2 h', zero_mul, zero_mul]
      _ = ⨅ v ∈ ν.support, g (cstep NP hNP S (prog v) x) c := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' v, ν v * g (cstep NP hNP S (prog v) x) c := by
          calc (⨅ v ∈ ν.support, g (cstep NP hNP S (prog v) x) c)
              = ∑' v, ν v * ⨅ v ∈ ν.support, g (cstep NP hNP S (prog v) x) c := by
                rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            _ ≤ ∑' v, ν v * g (cstep NP hNP S (prog v) x) c := by
                refine ENNReal.tsum_le_tsum fun v => ?_
                by_cases hv : v ∈ ν.support
                · gcongr; exact iInf₂_le v hv
                · rw [PMF.apply_eq_zero_iff _ _ |>.2 hv, zero_mul, zero_mul]
  · exact h ω x hg hb f g b c hfg hbad
end doom
section badx
variable (P : WPar w K m₁ m₂) (O : Oracle w)
def BadXI (X : ℕ) (ω : P.St) : Prop :=
  Bad P ω ∨ ∃ x, ω.sl X = .real x ∧ badX (ω.gl X) x.S₁ x.S₂ = true
theorem rep_append (L : List (Option (Word w))) (q : Option (Word w)) (h : rep L = true) :
    rep (L ++ [q]) = true := by
  simp only [rep, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  intro hn
  apply h
  rw [List.filter_append] at hn
  exact hn.sublist (List.sublist_append_left _ _)
theorem badX_append (L : List (Option (Word w))) (q : Option (Word w)) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) (h : badX L S₁ S₂ = true) : badX (L ++ [q]) S₁ S₂ = true := by
  unfold badX at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (rep_append L q h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
theorem mkX_own (X : ℕ) (ω : P.St) : mkX P X ω (ω.gl X) (ω.sl X) = ω := by
  cases ω
  simp only [mkX, Function.update_eq_self]
theorem stepF_badXI {X : ℕ} (hX : 0 < X) (e : Ev P.Lab) (hb : e ≠ .bld X) (he : e ≠ .ext X)
    (ω : P.St) (h : BadXI P X ω) : ∀ ω' ∈ (stepF P 0 O e ω).support, BadXI P X ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hbx⟩
  · rcases hB with hd | hf
    · exact Or.inl (Or.inl (stepF_dead P 0 O e ω hd ω' hω'))
    · exact Or.inl (Or.inr (stepF_flag P 0 O e ω hf ω' hω'))
  by_cases hoff : e.off X
  · rw [← mkX_own P X ω, stepF_frame P 0 O X e hoff, PMF.support_map] at hω'
    obtain ⟨ω'', -, rfl⟩ := hω'
    refine Or.inr ⟨x, ?_, ?_⟩
    · rw [mkX_sl_self, hsl]
    · rw [mkX_gl_self]; exact hbx
  ·
    cases e with
    | env l => exact absurd trivial hoff
    | mrg i => exact absurd trivial hoff
    | bld i => exact absurd (by intro h; exact hb (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | ext i => exact absurd (by intro h; exact he (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | lk i =>
      have hi : i = X := by simpa [Ev.off] using hoff
      subst hi
      rw [stepF, PMF.support_map] at hω'
      obtain ⟨o, ho, rfl⟩ := hω'
      simp only [stepN, lkS, if_neg (show ¬ i ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
      obtain ⟨o', -, rfl⟩ := ho
      rcases o' with _ | ⟨r', mem', tr⟩
      · exact Or.inl (Or.inl rfl)
      · refine Or.inr ⟨⟨x.tb, x.S₁, x.S₂, r', mem',
          x.h ++ [(combAnswer x.S₁ x.S₂ (gq P i ω) (answer r'), tr)]⟩, ?_, ?_⟩
        · show (lkR P i ω x r' mem' tr).sl i = _
          simp only [lkR, Function.update_self]
        · show badX ((lkR P i ω x r' mem' tr).gl i) x.S₁ x.S₂ = true
          simp only [lkR, Function.update_self]
          exact badX_append _ _ _ _ hbx
theorem stepF_ext_bad {X : ℕ} (hX : 0 < X) (ω : P.St) (h : BadXI P X ω) :
    ∀ ω' ∈ (stepF P 0 O (.ext X) ω).support, Bad P ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hbx⟩
  · rcases hB with hd | hf
    · exact Or.inl (stepF_dead P 0 O _ ω hd ω' hω')
    · exact Or.inr (stepF_flag P 0 O _ ω hf ω' hω')
  rw [stepF, PMF.support_map] at hω'
  obtain ⟨o, ho, rfl⟩ := hω'
  simp only [stepN, extS, if_neg (show ¬ X ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
  obtain ⟨o', -, rfl⟩ := ho
  rcases o' with _ | ⟨r3, mem3, te⟩
  · exact Or.inl rfl
  · refine Or.inr ?_
    show (finW P X ω _).flag = true
    simp only [finW, hbx, Bool.or_true]
theorem runF_badXI {X : ℕ} (hX : 0 < X) : ∀ (l : List (Ev P.Lab)), (∀ e ∈ l, e ≠ .bld X ∧ e ≠ .ext X) →
    ∀ ω, BadXI P X ω → ∀ ω' ∈ (runF P 0 O l ω).support, BadXI P X ω'
  | [], _, ω, h, ω', hω' => by
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at hω'; subst hω'; exact h
  | e :: l, hl, ω, h, ω', hω' => by
    rw [runF, PMF.mem_support_bind_iff] at hω'
    obtain ⟨ω1, h1, h2⟩ := hω'
    have he := hl e (List.mem_cons_self ..)
    exact runF_badXI hX l (fun e' h' => hl e' (List.mem_cons_of_mem _ h')) ω1
      (stepF_badXI P O hX e he.1 he.2 ω h ω1 h1) ω' h2
theorem doom_badX {X : ℕ} (hX : 0 < X) (l₁ l₂ : List (Ev P.Lab))
    (hl : ∀ e ∈ l₁, e ≠ .bld X ∧ e ≠ .ext X) (ω : P.St) (h : BadXI P X ω) :
    Doom P O (l₁ ++ Ev.ext X :: l₂) ω := by
  refine (doom_append P O l₁ _ ω).2 fun ω1 h1 => ?_
  have h1' := runF_badXI P O hX l₁ hl ω h ω1 h1
  refine (doom_append P O [Ev.ext X] l₂ ω1).2 fun ω2 h2 => ?_
  have hb : Bad P ω2 := by
    rw [runF, PMF.mem_support_bind_iff] at h2
    obtain ⟨ω3, h3, h4⟩ := h2
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h4
    rw [h4]
    exact stepF_ext_bad P O hX ω1 h1' ω3 h3
  exact bad_doom P O l₂ ω2 hb
end badx
end Headline.WDoom
end
section
set_option autoImplicit false
namespace Headline.WReach
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.WOram Headline.WSim Headline.WDoom
variable {w K m₁ m₂ : ℕ}
section lk
variable {n : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
theorem lkX_len (a : OblivHT.Adversary w n) : ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h0 : LHist w)
    (r' : Regs w K) (m' : Mem w) (h : LHist w),
    some (r', m', h) ∈ (realLookupsX M fuel O a S₁ S₂ T r m h0).support → h.length = h0.length + T
  | 0, r, m, h0, r', m', h, hh => by
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at hh
    rw [hh.2.2]; rfl
  | T + 1, r, m, h0, r', m', h, hh => by
    simp only [realLookupsX, PMF.mem_support_bind_iff] at hh
    obtain ⟨o, -, ho⟩ := hh
    rcases o with _ | ⟨r1, m1, tr⟩
    · simp at ho
    · have := lkX_len a T r1 m1 _ r' m' h ho
      rw [this, List.length_append, List.length_singleton]; omega
theorem lkX_congr (a a' : OblivHT.Adversary w n) : ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h0 : LHist w),
    (∀ h : LHist w, h.length < h0.length + T → a.next h = a'.next h) →
    realLookupsX M fuel O a S₁ S₂ T r m h0 = realLookupsX M fuel O a' S₁ S₂ T r m h0
  | 0, _, _, _, _ => rfl
  | T + 1, r, m, h0, hq => by
    simp only [realLookupsX]
    rw [hq h0 (by omega)]
    congr 1; funext o
    rcases o with _ | ⟨r1, m1, tr⟩
    · rfl
    · exact lkX_congr a a' T r1 m1 _ fun h hh => hq h (by
        rw [List.length_append, List.length_singleton] at hh; omega)
theorem lkX_snoc (a : OblivHT.Adversary w n) : ∀ (T : ℕ) (r0 : Regs w K) (m0 : Mem w) (h0 : LHist w)
    (r : Regs w K) (m : Mem w) (h : LHist w) (r' : Regs w K) (m' : Mem w) (tr : Trace),
    some (r, m, h) ∈ (realLookupsX M fuel O a S₁ S₂ T r0 m0 h0).support →
    some (r', m', tr) ∈ (M.run O fuel (setIn r (lookupCmdX S₁ S₂ (a.next h))) m).support →
    some (r', m', h ++ [(combAnswer S₁ S₂ (a.next h) (answer r'), tr)]) ∈
      (realLookupsX M fuel O a S₁ S₂ (T + 1) r0 m0 h0).support
  | 0, r0, m0, h0, r, m, h, r', m', tr, h1, h2 => by
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    simp only [realLookupsX, PMF.mem_support_bind_iff]
    exact ⟨_, h2, by simp⟩
  | T + 1, r0, m0, h0, r, m, h, r', m', tr, h1, h2 => by
    rw [realLookupsX, PMF.mem_support_bind_iff] at h1
    obtain ⟨o, ho, h1⟩ := h1
    rcases o with _ | ⟨r1, m1, tr1⟩
    · simp at h1
    · rw [realLookupsX, PMF.mem_support_bind_iff]
      exact ⟨_, ho, lkX_snoc a T r1 m1 _ r m h r' m' tr h1 h2⟩
end lk
section reach
variable (P : WPar w K m₁ m₂) (O : Oracle w)
theorem reach_bld (X : ℕ) (I : Fin (P.n X) → Elem w) (r1 : Regs w K) (mem1 : Mem w) (tb : Trace)
    (h : some (r1, mem1, tb) ∈
      ((P.M X).run O (P.fu X) (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)).support) :
    Reach P O X ⟨tb, readArrAt (3 * P.n X) m₁ mem1, readArrAt (3 * P.n X + 3 * m₁) m₂ mem1, r1, mem1, []⟩ :=
  ⟨I, [], r1, mem1, h, rfl, rfl, by simp [realLookupsX]⟩
theorem reach_lk (X : ℕ) (x : WSys.XSt w K m₁ m₂) (hx : Reach P O X x) (q : Option (Word w))
    (r' : Regs w K) (mem' : Mem w) (tr : Trace)
    (h : some (r', mem', tr) ∈ ((P.M X).run O (P.fu X) (setIn x.r (lookupCmdX x.S₁ x.S₂ q)) x.mem).support) :
    Reach P O X ⟨x.tb, x.S₁, x.S₂, r', mem', x.h ++ [(combAnswer x.S₁ x.S₂ q (answer r'), tr)]⟩ := by
  obtain ⟨I, qs, r1, mem1, hb, h1, h2, hl⟩ := hx
  have hlen := lkX_len (P.M X) (P.fu X) O x.S₁ x.S₂ (advQ I qs) _ _ _ _ _ _ _ hl
  simp only [List.length_nil, Nat.zero_add] at hlen
  refine ⟨I, qs ++ [q], r1, mem1, hb, h1, h2, ?_⟩
  have hc : realLookupsX (P.M X) (P.fu X) O (advQ I qs) x.S₁ x.S₂ qs.length r1 mem1 [] =
      realLookupsX (P.M X) (P.fu X) O (advQ I (qs ++ [q])) x.S₁ x.S₂ qs.length r1 mem1 [] :=
    lkX_congr (P.M X) (P.fu X) O x.S₁ x.S₂ _ _ _ _ _ _ fun hh hl' => by
      simp only [advQ, List.length_nil, Nat.zero_add] at hl' ⊢
      rw [List.getD_append _ _ _ _ hl']
  rw [hc] at hl
  have hq : (advQ I (qs ++ [q])).next x.h = q := by
    simp only [advQ, hlen]
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  have := lkX_snoc (P.M X) (P.fu X) O x.S₁ x.S₂ (advQ I (qs ++ [q])) qs.length r1 mem1 [] x.r x.mem x.h
    r' mem' tr hl (by rw [hq]; exact h)
  rw [hq] at this
  simpa only [List.length_append, List.length_singleton] using this
theorem reach_cost {Cb Cl Ce : ℝ} {Sp : ℕ} (X : ℕ)
    (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp) (x : WSys.XSt w K m₁ m₂)
    (hx : Reach P O X x) (r3 : Regs w K) (mem3 : Mem w) (te : Trace)
    (h : some (r3, mem3, te) ∈ ((P.M X).run O (P.fu X) (setIn x.r extractCmd) x.mem).support) :
    (∀ p ∈ x.h, (p.2.length : ℝ) ≤ Cl) ∧
      (∀ e ∈ x.tb ++ x.h.flatMap (fun p => p.2) ++ te, e.2 < Sp) := by
  obtain ⟨I, qs, r1, mem1, hb, h1, h2, hl⟩ := hx
  have hs : some (x.tb, x.S₁, x.S₂, x.h, readArr (P.n X) mem3, te) ∈
      (realWithX m₁ m₂ (P.M X) (P.fu X) O (advQ I qs) qs.length 1).support := by
    simp only [realWithX, PMF.mem_support_bind_iff]
    refine ⟨some (r1, mem1, x.tb), by simpa [advQ] using hb, ?_⟩
    dsimp only
    rw [← h1, ← h2]
    simp only [PMF.mem_support_bind_iff]
    refine ⟨some (x.r, x.mem, x.h), hl, ?_⟩
    simp only [PMF.support_map, Set.mem_image]
    exact ⟨some (r3, mem3, te), h, rfl⟩
  have := hc O (advQ I qs) qs.length 1 _ hs
  exact ⟨this.2.1, this.2.2.2⟩
end reach
section doomc
variable (P : WPar w K m₁ m₂) (O : Oracle w) (X : ℕ) (Cl : ℝ) (Sp : ℕ)
def Over (x : WSys.XSt w K m₁ m₂) : Prop :=
  (∃ p ∈ x.h, Cl < (p.2.length : ℝ)) ∨ ∃ p ∈ x.h, ∃ e ∈ p.2, Sp ≤ e.2
def OverXI (ω : P.St) : Prop :=
  Bad P ω ∨ ∃ x, ω.sl X = .real x ∧ Reach P O X x ∧ Over Cl Sp x
theorem over_snoc (x : WSys.XSt w K m₁ m₂) (hx : Over Cl Sp x) (tb : Trace) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) (r : Regs w K) (mem : Mem w) (z : Option (Word w) × Trace) :
    Over Cl Sp (⟨tb, S₁, S₂, r, mem, x.h ++ [z]⟩ : WSys.XSt w K m₁ m₂) := by
  rcases hx with ⟨p, hp, h⟩ | ⟨p, hp, e, he, h⟩
  · exact Or.inl ⟨p, List.mem_append_left _ hp, h⟩
  · exact Or.inr ⟨p, List.mem_append_left _ hp, e, he, h⟩
theorem stepF_overXI (hX : 0 < X) (e : Ev P.Lab) (hb : e ≠ .bld X) (he : e ≠ .ext X)
    (ω : P.St) (h : OverXI P O X Cl Sp ω) : ∀ ω' ∈ (stepF P 0 O e ω).support, OverXI P O X Cl Sp ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hre, hov⟩
  · rcases hB with hd | hf
    · exact Or.inl (Or.inl (stepF_dead P 0 O e ω hd ω' hω'))
    · exact Or.inl (Or.inr (stepF_flag P 0 O e ω hf ω' hω'))
  by_cases hoff : e.off X
  · rw [← mkX_own P X ω, stepF_frame P 0 O X e hoff, PMF.support_map] at hω'
    obtain ⟨ω'', -, rfl⟩ := hω'
    exact Or.inr ⟨x, by rw [mkX_sl_self, hsl], hre, hov⟩
  · cases e with
    | env l => exact absurd trivial hoff
    | mrg i => exact absurd trivial hoff
    | bld i => exact absurd (by intro h; exact hb (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | ext i => exact absurd (by intro h; exact he (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | lk i =>
      have hi : i = X := by simpa [Ev.off] using hoff
      subst hi
      rw [stepF, PMF.support_map] at hω'
      obtain ⟨o, ho, rfl⟩ := hω'
      simp only [stepN, lkS, if_neg (show ¬ i ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      rcases o' with _ | ⟨r', mem', tr⟩
      · exact Or.inl (Or.inl rfl)
      · refine Or.inr ⟨⟨x.tb, x.S₁, x.S₂, r', mem',
          x.h ++ [(combAnswer x.S₁ x.S₂ (gq P i ω) (answer r'), tr)]⟩, ?_, ?_, ?_⟩
        · show (lkR P i ω x r' mem' tr).sl i = _
          simp only [lkR, Function.update_self]
        · exact reach_lk P O i x hre _ r' mem' tr ho'
        · exact over_snoc Cl Sp x hov _ _ _ _ _ _
theorem stepF_ext_overBad {Cb Ce : ℝ} (hX : 0 < X)
    (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp) (ω : P.St) (h : OverXI P O X Cl Sp ω) :
    ∀ ω' ∈ (stepF P 0 O (.ext X) ω).support, Bad P ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hre, hov⟩
  · rcases hB with hd | hf
    · exact Or.inl (stepF_dead P 0 O _ ω hd ω' hω')
    · exact Or.inr (stepF_flag P 0 O _ ω hf ω' hω')
  rw [stepF, PMF.support_map] at hω'
  obtain ⟨o, ho, rfl⟩ := hω'
  simp only [stepN, extS, if_neg (show ¬ X ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rcases o' with _ | ⟨r3, mem3, te⟩
  · exact Or.inl rfl
  · exfalso
    obtain ⟨hcl, hsp⟩ := reach_cost P O X hc x hre r3 mem3 te ho'
    rcases hov with ⟨p, hp, hlt⟩ | ⟨p, hp, e, he, hle⟩
    · exact absurd (hcl p hp) (not_le.2 hlt)
    · have := hsp e (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, he⟩)))
      omega
theorem runF_overXI (hX : 0 < X) : ∀ (l : List (Ev P.Lab)), (∀ e ∈ l, e ≠ .bld X ∧ e ≠ .ext X) →
    ∀ ω, OverXI P O X Cl Sp ω → ∀ ω' ∈ (runF P 0 O l ω).support, OverXI P O X Cl Sp ω'
  | [], _, ω, h, ω', hω' => by
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at hω'; subst hω'; exact h
  | e :: l, hl, ω, h, ω', hω' => by
    rw [runF, PMF.mem_support_bind_iff] at hω'
    obtain ⟨ω1, h1, h2⟩ := hω'
    have he := hl e (List.mem_cons_self ..)
    exact runF_overXI hX l (fun e' h' => hl e' (List.mem_cons_of_mem _ h')) ω1
      (stepF_overXI P O X Cl Sp hX e he.1 he.2 ω h ω1 h1) ω' h2
theorem doom_cost {Cb Ce : ℝ} (hX : 0 < X) (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp)
    (l₁ l₂ : List (Ev P.Lab)) (hl : ∀ e ∈ l₁, e ≠ .bld X ∧ e ≠ .ext X) (ω : P.St)
    (h : OverXI P O X Cl Sp ω) : Doom P O (l₁ ++ Ev.ext X :: l₂) ω := by
  refine (doom_append P O l₁ _ ω).2 fun ω1 h1 => ?_
  have h1' := runF_overXI P O X Cl Sp hX l₁ hl ω h ω1 h1
  refine (doom_append P O [Ev.ext X] l₂ ω1).2 fun ω2 h2 => ?_
  have hb : Bad P ω2 := by
    rw [runF, PMF.mem_support_bind_iff] at h2
    obtain ⟨ω3, h3, h4⟩ := h2
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h4
    rw [h4]
    exact stepF_ext_overBad P O X Cl Sp hX hc ω1 h1' ω3 h3
  exact bad_doom P O l₂ ω2 hb
end doomc
end Headline.WReach
end
section
set_option autoImplicit false
namespace Headline.WOL
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.WOram Headline.WInst Headline.WSched Headline.Access Headline.DView CombX.Call Headline.CCall Headline.HSched Headline.HInst Headline.RInst Headline.HBud
variable {w : ℕ}
variable (P : Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL)
theorem absorb_wt {m₁ m₂ : ℕ} (X : ℕ) (r : WR w)
    (z : Trace × (Fin m₁ → Elem w) × (Fin m₂ → Elem w) × LHist w × Trace) :
    (absorb P X r z).wt = r.wt ++ (if X ∈ P.srcs r.c then freshSt P X r z.2.1 z.2.2.1 else []) := rfl
theorem absorb_wt_src {m₁ m₂ : ℕ} (X : ℕ) (r : WR w)
    (z : Trace × (Fin m₁ → Elem w) × (Fin m₂ → Elem w) × LHist w × Trace) (h : X ∈ P.srcs r.c) :
    (absorb P X r z).wt = r.wt ++ freshSt P X r z.2.1 z.2.2.1 := by
  rw [absorb_wt, if_pos h]
theorem absorb_wt_nsrc {m₁ m₂ : ℕ} (X : ℕ) (r : WR w)
    (z : Trace × (Fin m₁ → Elem w) × (Fin m₂ → Elem w) × LHist w × Trace) (h : X ∉ P.srcs r.c) :
    (absorb P X r z).wt = r.wt := by
  rw [absorb_wt, if_neg h, List.append_nil]
end Headline.WOL
end
section
set_option autoImplicit false
namespace Headline.WMark
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WOL Headline.Rebuild
variable {w : ℕ}
theorem markInv_build (P : Pub w) (X : ℕ) (lg : List (ℕ × ℕ)) :
    MarkInv P X lg (X * P.p0) (fun _ => false) := by
  intro k _
  simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
  intro q _ h1 h2; omega
theorem markInv_step (P : Pub w) (X : ℕ) (lg : List (ℕ × ℕ)) {t t' : ℕ} (p : RPar w) (c : ℕ)
    (σ : ℕ → ℕ → Bool) (V : List (Ent w)) (i : ℕ) (hkeep : keepL p c i) (hXt : X * P.p0 ≤ t) (htt : t ≤ t')
    (h : MarkInv P X lg t (σ i))
    (hV : ∀ k, k < 2 ^ w - 1 → (hdFr V k = true ↔ ∃ q ∈ lg, t ≤ q.1 ∧ q.1 < t' ∧ q.2 = k)) :
    MarkInv P X lg t' (σR p c σ V i) := by
  intro k hk
  simp only [σR, decide_eq_true hkeep, Bool.true_and, Bool.or_eq_true, h k hk, hV k hk]
  constructor
  · rintro (⟨q, hq, h1, h2, h3⟩ | ⟨q, hq, h1, h2, h3⟩)
    · exact ⟨q, hq, h1, by omega, h3⟩
    · exact ⟨q, hq, by omega, h2, h3⟩
  · rintro ⟨q, hq, h1, h2, h3⟩
    by_cases hq1 : q.1 < t
    · exact Or.inl ⟨q, hq, h1, hq1, h3⟩
    · exact Or.inr ⟨q, hq, by omega, h2, h3⟩
theorem hV_of_fresh {m₁ m₂ L : ℕ} {live : ℕ → Bool} {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)}
    {σ : ℕ → ℕ → Bool} {F B : List (Ent w)} (hL : 8 * L ≤ 2 ^ w) (hF : ∀ e ∈ F, tagSt (e 1) = 0)
    (hB : BOk L live St σ B) (lg : List (ℕ × ℕ)) (t t' : ℕ)
    (hFk : ∀ k, k < 2 ^ w - 1 → ((∃ e ∈ F, key e = k) ↔ ∃ q ∈ lg, t ≤ q.1 ∧ q.1 < t' ∧ q.2 = k)) :
    ∀ k, k < 2 ^ w - 1 → (hdFr (F ++ B) k = true ↔ ∃ q ∈ lg, t ≤ q.1 ∧ q.1 < t' ∧ q.2 = k) :=
  fun k hk => (hdFr_dv hL hF hB hk).trans (hFk k hk)
end Headline.WMark
end
section
set_option autoImplicit false
namespace Headline.WPre
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall Headline.Access Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WAccF Headline.PCorr
variable {w : ℕ}
section lift
variable (NP : ℕ) (hNP : 0 < NP)
theorem ievl_liftH (S : ℕ → Trace) : ∀ (p : List (PIns (CS w) w)) (h : Hist w) (s : CS w)
    (D : Fin NP → Word w) (i : ℕ),
    ievl NP hNP (p.map liftH) (h, s) D S i =
      ((h, (ievl NP hNP p s D S i).1), (ievl NP hNP p s D S i).2.1, (ievl NP hNP p s D S i).2.2.1,
        (ievl NP hNP p s D S i).2.2.2) := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons ins p ih =>
    intro h s D i
    cases ins with
    | up u => exact ih h (u s) D i
    | acc q u =>
      simp only [List.map_cons, liftH, ievl]
      rw [ih]
theorem detU_some (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (rh : Regs w 1021) (mh : Mem w)
    (t : Trace) (s : DS w) (b : Hist w) :
    detU d (some (rh, mh, t), s, b) = (some ((d rh mh).1, (d rh mh).2.1, t ++ (d rh mh).2.2), s, b) := rfl
end lift
section glue
variable (a : APar w) (c : ℕ) (S : ℕ → Trace)
theorem ievl_preA (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (b : Hist w)
    (D : Fin a.NP → Word w) (mL : Mem w) (i : ℕ) (hD : ∀ j : Fin a.NP, D j = mL j)
    (hA : AddrRun a.NP (a.pL c) (getDS (entU rh)) mL)
    (hg : gok a.SpP (a.CP c) (gcnt (entU rh)) (seg S (a.pL c) (getDS (entU rh)) mL i) = true) :
    (ievl a.NP a.hNP (preA a c) (some (rh, mh, t), ds, b) D S i).1 =
      (some (spU (setLx (lkU (dctl (a.pL c) (entU rh) (seg S (a.pL c) (getDS (entU rh)) mL i))) 990),
          svMem a.sbP (lkU (dctl (a.pL c) (entU rh) (seg S (a.pL c) (getDS (entU rh)) mL i))) mh 990,
          t ++ (relT a.baseP (trs (seg S (a.pL c) (getDS (entU rh)) mL i)) ++ svTr a.sbP 990)),
        (lexec (a.pL c) (getDS (entU rh)) mL).1, seg S (a.pL c) (getDS (entU rh)) mL i) ∧
    (∀ j : Fin a.NP, (ievl a.NP a.hNP (preA a c) (some (rh, mh, t), ds, b) D S i).2.1 j =
      (lexec (a.pL c) (getDS (entU rh)) mL).2.1 j) ∧
    cntQ (preA a c) = Dict.cnt (a.pL c) := by
  have hs : startU ((some (entU rh, mh, t ++ []), ds, b) : CS w) =
      (some (entU rh, mh, t ++ []), getDS (entU rh), []) := rfl
  have e := ievl_dopProg a.NP a.hNP a.baseP a.SpP S (a.pL c) (a.CP c) (some (entU rh, mh, t ++ []), ds, b) D mL i hD
    (by rw [hs]; exact hA)
  rw [hs] at e
  simp only at e
  simp only [preA, List.singleton_append, ievl_up, detU_some]
  rw [ievl_append_full]
  rw [e.1]
  rw [finD_ok a.baseP a.SpP _ _ _ _ _ _ _ hg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ievl, detU_some, List.append_nil, List.append_assoc]
  · intro j
    simp only [ievl]
    exact e.2.1 j
  · simp only [cntQ, cntQ_append, cntQ_dopProg, Nat.add_zero]
end glue
end Headline.WPre
end
section
set_option autoImplicit false
namespace Headline.WRel
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched
section sched
variable {Lab : Type} (P0 K : ℕ) (G : Glue Lab) (T : ℕ)
def restL (c j : ℕ) : List (Ev Lab) :=
  (List.range' j (K - j)).flatMap (lvl P0 K G T c) ++
    (envs (G.gb c) ++ (rbd P0 G T c ++ restA P0 K G T (c + 1)))
theorem restA_of_lt {c : ℕ} (hc : c < T) :
    restA P0 K G T c = envs (G.ga c) ++ restL P0 K G T c 0 := by
  simp only [restA, restL]
  rw [show T - c = (T - (c + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
  simp only [acc, lks, List.range_eq_range', Nat.sub_zero, List.append_assoc]
theorem restL_of_lt (c : ℕ) {j : ℕ} (hj : j < K) :
    restL P0 K G T c j = lvl P0 K G T c j ++ restL P0 K G T c (j + 1) := by
  simp only [restL]
  rw [show K - j = (K - (j + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]
theorem restL_K (c : ℕ) :
    restL P0 K G T c K = envs (G.gb c) ++ (rbd P0 G T c ++ restA P0 K G T (c + 1)) := by
  simp [restL]
def NoBE (X : ℕ) (l : List (Ev Lab)) : Prop := ∀ e ∈ l, e ≠ Ev.bld X ∧ e ≠ Ev.ext X
theorem split_ext (X : ℕ) : ∀ (l : List (Ev Lab)) (n : ℕ) (M : List (Ev Lab)),
    l.filter (Ev.isX X) = List.replicate n (Ev.lk X) ++ Ev.ext X :: M →
    ∃ l₁ l₂, l = l₁ ++ Ev.ext X :: l₂ ∧ NoBE X l₁
  | [], n, M, h => by cases n <;> simp at h
  | e :: l, n, M, h => by
    by_cases he : e.isX X = true
    · rw [List.filter_cons_of_pos he] at h
      cases n with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
        exact ⟨[], l, by rw [h.1]; rfl, fun _ h => (List.not_mem_nil h).elim⟩
      | succ n =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
        obtain ⟨l₁, l₂, hl, hn⟩ := split_ext X l n M h.2
        refine ⟨e :: l₁, l₂, by rw [hl]; rfl, fun e' he' => ?_⟩
        rcases List.mem_cons.1 he' with rfl | h'
        · rw [h.1]; exact ⟨by simp, by simp⟩
        · exact hn e' h'
    · rw [List.filter_cons_of_neg he] at h
      obtain ⟨l₁, l₂, hl, hn⟩ := split_ext X l n M h
      refine ⟨e :: l₁, l₂, by rw [hl]; rfl, fun e' he' => ?_⟩
      rcases List.mem_cons.1 he' with rfl | h'
      · constructor <;> (intro hc; subst hc; simp [Ev.isX] at he)
      · exact hn e' h'
variable {P0 K}
theorem filt_lvl_ne {X c i : ℕ} (hi : i ≠ tgt K X) :
    (lvl P0 K G T c i).filter (Ev.isX X) = [] := by
  simp only [lvl, List.filter_append, envs_filter, List.nil_append]
  split_ifs with hf
  · have hb : bt K (c / P0) i ≠ X := by
      intro hb; apply hi; rw [← hb]; exact (fullR_bt K _ i hf).2.1.symm
    rw [List.filter_cons, if_neg (by simp [Ev.isX, hb])]
    unfold extIf; split_ifs <;> simp [Ev.isX, hb]
  · rfl
theorem life_tail {X : ℕ} :
    ∀ n c', T - c' = n → c' < T → aliveB K X (c' / P0) = true →
      ∃ k M, (List.range' c' (T - c')).flatMap (fun c'' =>
          if aliveB K X (c'' / P0) = true then Ev.lk X :: extIf P0 K T c'' X else ([] : List (Ev Lab))) =
        List.replicate (k + 1) (Ev.lk X) ++ Ev.ext X :: M
  | 0, c', hn, hc, _ => by omega
  | n + 1, c', hn, hc, ha => by
    rw [show T - c' = (T - (c' + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, if_pos ha]
    by_cases he : c' + 1 = T ∨ aliveB K X ((c' + 1) / P0) = false
    · rw [extIf, if_pos he]
      exact ⟨0, _, rfl⟩
    · push Not at he
      have ha' : aliveB K X ((c' + 1) / P0) = true := by simpa using he.2
      obtain ⟨k, M, hk⟩ := life_tail n (c' + 1) (by omega) (by omega) ha'
      refine ⟨k + 1, M, ?_⟩
      rw [extIf, if_neg (by push Not; exact ⟨he.1, by simpa using ha'⟩), hk]
      simp [List.replicate_succ]
theorem sched_fact (hP : 0 < P0) (hK : 0 < K) {c j : ℕ} (hc : c < T)
    (hf : fullR K (c / P0) j = true) :
    ∃ l₁ l₂, extIf P0 K T c (bt K (c / P0) j) ++ restL P0 K G T c (j + 1) =
      l₁ ++ Ev.ext (bt K (c / P0) j) :: l₂ ∧ NoBE (bt K (c / P0) j) l₁ := by
  set X := bt K (c / P0) j with hXdef
  obtain ⟨hX1, htX, hXc⟩ := fullR_bt K _ j hf
  rw [← hXdef] at hX1 htX hXc
  have hal : aliveB K X (c / P0) = true := by rw [alive_iff, htX]; exact ⟨hf, rfl⟩
  have hXP : X * P0 ≤ c := by
    have := Nat.mul_le_mul_right P0 hXc
    exact le_trans this (Nat.div_mul_le_self c P0)
  by_cases he : c + 1 = T ∨ aliveB K X ((c + 1) / P0) = false
  · refine ⟨[], restL P0 K G T c (j + 1), ?_, fun _ h => (List.not_mem_nil h).elim⟩
    rw [extIf, if_pos he]; rfl
  · push Not at he
    have ha' : aliveB K X ((c + 1) / P0) = true := by simpa using he.2
    have hext : extIf P0 K T c X = ([] : List (Ev Lab)) := by
      rw [extIf, if_neg (by push Not; exact ⟨he.1, by simpa using ha'⟩)]
    rw [hext, List.nil_append]
    have hlv : ((List.range' (j + 1) (K - (j + 1))).flatMap (lvl P0 K G T c)).filter (Ev.isX X) = [] := by
      rw [List.filter_flatMap]
      apply flatMap_nil'
      intro i hi
      rw [List.mem_range'_1] at hi
      exact filt_lvl_ne G T (by omega)
    have hrb : (rbd P0 G T c).filter (Ev.isX X) = [] := by
      rw [filt_rbd G T, if_neg (rbd_none hP (by omega))]
    have hra : (restA P0 K G T (c + 1)).filter (Ev.isX X) =
        (List.range' (c + 1) (T - (c + 1))).flatMap (fun c'' =>
          if aliveB K X (c'' / P0) = true then Ev.lk X :: extIf P0 K T c'' X else ([] : List (Ev Lab))) := by
      rw [restA, List.filter_flatMap]
      refine List.flatMap_congr fun c'' hc'' => ?_
      rw [List.mem_range'_1] at hc''
      rw [filt_acc G T hK, if_neg (rbd_none hP (by omega)), List.append_nil]
    obtain ⟨k, M, hk⟩ := life_tail (K := K) (P0 := P0) T (X := X) _ (c + 1) rfl (by omega) ha'
    refine split_ext X _ (k + 1) M ?_
    rw [restL, List.filter_append, List.filter_append, List.filter_append, hlv, envs_filter, hrb, hra, hk]
    simp
end sched
section wpw
variable {w KR m₁ m₂ : ℕ} (Pb : WOL.Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL)
variable (n : ℕ → ℕ) (M : ℕ → Machine w KR) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w) (O : Oracle w)
theorem runF_env (l : WOL.WLab) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) :
    runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O [Ev.env l] ω =
      PMF.pure { ω with r := WOL.eg Pb A l ω.r () } := by
  simp only [runF, stepF, stepN, WPW, PMF.pure_map, Option.getD_some, PMF.pure_bind]
end wpw
section guard
open Headline.DOpP Headline.GCall Headline.DOp Headline.Dict Headline.PExec Headline.Regmap
variable {w : ℕ}
theorem gok_eq_gokT (Sp C : ℕ) : ∀ (g : ℕ) (hs : Hist w), gok Sp C g hs = gokT Sp C g (hs.map Prod.snd)
  | _, [] => rfl
  | g, x :: hs => by simp only [gok, gokT, List.map_cons, gok_eq_gokT Sp C _ hs]
theorem gokT_mono (Sp C : ℕ) : ∀ (ts : List Trace) (g g' : ℕ), g ≤ g' → gokT Sp C g' ts = true →
    gokT Sp C g ts = true
  | [], _, _, _, _ => rfl
  | t :: ts, g, g', hg, h => by
    simp only [gokT, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, by omega⟩, gokT_mono Sp C ts _ _ (by omega) h.2⟩
theorem seg_traces {σ : Type} (S : ℕ → Trace) : ∀ (p : List (LIns σ w)) (s : σ) (m : Mem w) (i : ℕ),
    (seg S p s m i).map Prod.snd = (List.range (Dict.cnt p)).map fun k => S (i + k) := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons ins p ih =>
    intro s m i
    cases ins with
    | up u => exact ih _ _ _
    | rd ad u =>
      simp only [seg, List.map_cons, Dict.cnt, List.range_succ_eq_map, List.map_map, Nat.add_zero]
      rw [ih]
      congr 1
      exact List.map_congr_left fun k _ => by simp only [Function.comp]; congr 1; omega
    | wr ad v u =>
      simp only [seg, List.map_cons, Dict.cnt, List.range_succ_eq_map, List.map_map, Nat.add_zero]
      rw [ih]
      congr 1
      exact List.map_congr_left fun k _ => by simp only [Function.comp]; congr 1; omega
theorem gcnt_dstepR_le (r : Regs w 1021) (s : DS w) (g k : ℕ) : gcnt (dstepR r s g k) ≤ g := by
  by_cases hg : g < 2 ^ w * 2 ^ w
  · rw [gcnt_dstepR _ _ _ _ hg]
  · exact le_trans (gcnt_lt _).le (by omega)
theorem gcnt_dctl_le : ∀ (q : List (LIns (DS w) w)) (r : Regs w 1021) (hs : Hist w),
    gcnt (dctl q r hs) ≤ gcnt r + (hs.map fun x => x.2.length).sum := by
  intro q
  induction q with
  | nil => intro r hs; simp [dctl]
  | cons ins q ih =>
    intro r hs
    cases ins with
    | up u =>
      simp only [dctl]
      refine le_trans (ih _ hs) ?_
      rw [gcnt_setPc, gcnt_setDS]
    | rd ad u =>
      simp only [dctl]
      refine le_trans (ih _ _) ?_
      have h1 := gcnt_dstepR_le r (u (getDS r) (hs.headD (Word.zero w, [])).1)
        (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)
      cases hs with
      | nil => simp at h1 ⊢; omega
      | cons x hs => simp at h1 ⊢; omega
    | wr ad v u =>
      simp only [dctl]
      refine le_trans (ih _ _) ?_
      have h1 := gcnt_dstepR_le r (u (getDS r)) (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)
      cases hs with
      | nil => simp at h1 ⊢; omega
      | cons x hs => simp at h1 ⊢; omega
theorem sumLen_add (L : List Trace) (i n : ℕ) :
    sumLen L (i + n) = sumLen L i + (((List.range n).map fun k => L.getD (i + k) []).map List.length).sum := by
  induction n with
  | zero => simp [sumLen]
  | succ n ih =>
    rw [← Nat.add_assoc, sumLen, List.range_succ, List.map_append, List.sum_append, ← sumLen, ih,
      List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp [Nat.add_assoc]
end guard
section rel
open Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec
variable {w m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (P : WPar w 990 m₁ m₂)
  (ρ : P.R → WOL.WR w) (O : Oracle w)
def pgcnt (r : Regs w 1021) : ℕ := (r pgHi).val * 2 ^ w + (r pgLo).val
def VLA (P0 c k0 : ℕ) (r : WOL.WR w) : Prop :=
  ∀ k, k < 2 ^ w - 1 → ((∃ x ∈ r.V, key x = k) ∨ k = k0 ↔
    ∃ q ∈ r.lg, c / P0 * P0 ≤ q.1 ∧ q.1 < c + 1 ∧ q.2 = k)
def GoodL (c j : ℕ) (ω : P.St) (x : CSt w a.NP) : Prop :=
  ∃ (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w),
    x.1.2 = (some (rh, mh, t), ds, bh) ∧
    x.1.1 = (ρ ω.r).h ∧ (ρ ω.r).c = c ∧ I3 c j rh ∧
    x.2.2 = (ρ ω.r).ip ∧ (ρ ω.r).ip = b.ipF c + Dict.cnt (a.pL c) ∧ (ρ ω.r).L = b.L ∧
    pgcnt rh ≤ sumLen b.L x.2.2 ∧ t = (ρ ω.r).tr ∧
    ((rh fdR).val = 1 ↔ (ρ ω.r).fnd = true) ∧ rh anR = (ρ ω.r).an ∧
    rh opR = (ρ ω.r).rq 0 ∧ rh adR = (ρ ω.r).rq 1 ∧ rh daR = (ρ ω.r).rq 2 ∧
    DVG a Pb b P ρ c ω x.2.1 (fun V => LInv V rh) ∧
    (∀ j' < a.L, a.full c j' = true → (j ≤ j' ∨ c + 1 < b.T) → SlotG a b P O c j' ω mh) ∧
    (∀ q ∈ (ρ ω.r).lg, q.1 < c ∨ q = (c, (rh adR).val)) ∧ (ρ ω.r).wt = [] ∧
    VLA b.P0 c (rh adR).val (ρ ω.r)
theorem vlA_of_vl {P0 c k0 : ℕ} {r r' : WOL.WR w} (hV : VL P0 c c r) (hlg : ∀ q ∈ r.lg, q.1 < c)
    (eV : r'.V = r.V) (elg : r'.lg = r.lg ++ [(c, k0)]) : VLA P0 c k0 r' := by
  intro k hk
  rw [eV, elg]
  constructor
  · rintro (h | rfl)
    · obtain ⟨q, hq, h1, h2, h3⟩ := (hV k hk).1 h
      exact ⟨q, List.mem_append_left _ hq, h1, by omega, h3⟩
    · exact ⟨(c, k), List.mem_append_right _ (List.mem_singleton_self _), Nat.div_mul_le_self c P0,
        Nat.lt_succ_self c, rfl⟩
  · rintro ⟨q, hq, h1, h2, h3⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact Or.inl ((hV k hk).2 ⟨q, hq, h1, hlg q hq, h3⟩)
    · rw [List.mem_singleton] at hq
      subst hq
      exact Or.inr h3.symm
theorem vl_of_vlA {P0 c k0 : ℕ} {r r' : WOL.WR w} (hV : VLA P0 c k0 r) (e0 : Ent w) (hk0 : key e0 = k0)
    (eV : r'.V = e0 :: r.V) (elg : r'.lg = r.lg) : VL P0 c (c + 1) r' := by
  intro k hk
  rw [eV, elg, ← hV k hk]
  constructor
  · rintro ⟨x, hx, hxk⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr (hxk.symm.trans hk0)
    · exact Or.inl ⟨x, hx, hxk⟩
  · rintro (⟨x, hx, hxk⟩ | rfl)
    · exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
    · exact ⟨e0, List.mem_cons_self .., hk0⟩
theorem vl_new {P0 c : ℕ} {r : WOL.WR w} (hP : P0 ∣ c) (hV : r.V = []) (hlg : ∀ q ∈ r.lg, q.1 < c) :
    VL P0 c c r := by
  intro k _
  rw [hV]
  constructor
  · rintro ⟨x, hx, -⟩; simp at hx
  · rintro ⟨q, hq, h1, -, -⟩
    have := hlg q hq
    rw [Nat.div_mul_cancel hP] at h1
    omega
theorem base_nonfresh {L : ℕ} {live : ℕ → Bool} {St : ℕ → (Fin m₁ → OblivHT.Elem w) × (Fin m₂ → OblivHT.Elem w)}
    {σ : ℕ → ℕ → Bool} {B : List (Ent w)} (hL : 8 * L ≤ 2 ^ w) (hB : BOk L live St σ B) {e : Ent w}
    (he : e ∈ B) (hk : key e < 2 ^ w - 1) : tagSt (e 1) ≠ 0 := by
  obtain ⟨i, -, -, -, -, h⟩ := ls_tag hL ((hB.memb e hk).1 he)
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
theorem find_fresh {V B : List (Ent w)} {k : ℕ} (hV : ∀ e ∈ V, tagSt (e 1) = 0)
    (hB : ∀ e ∈ B, key e = k → tagSt (e 1) ≠ 0) :
    ((∃ e, (V ++ B).find? (fk k) = some e ∧ tagSt (e 1) = 0) ↔ (V.find? (fk k)).isSome = true) ∧
    ∀ e, V.find? (fk k) = some e → (V ++ B).find? (fk k) = some e := by
  refine ⟨⟨fun ⟨e, he, ht⟩ => ?_, fun h => ?_⟩, fun e he => by rw [List.find?_append, he]; rfl⟩
  · rw [List.find?_append] at he
    cases hv : V.find? (fk k) with
    | some e' => rfl
    | none =>
      rw [hv] at he
      simp only [Option.none_or] at he
      exact absurd ht (hB e (List.mem_of_find?_eq_some he) (key_of_find he))
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
    exact ⟨e, by rw [List.find?_append, he]; rfl, hV e (List.mem_of_find?_eq_some he)⟩
theorem markInv_snoc (Pb : WOL.Pub w) (X : ℕ) (lg : List (ℕ × ℕ)) (t : ℕ) (s : ℕ → Bool) (q : ℕ × ℕ)
    (hq : t ≤ q.1) (h : MarkInv Pb X lg t s) : MarkInv Pb X (lg ++ [q]) t s := by
  intro k hk
  rw [h k hk]
  constructor
  · rintro ⟨q', hq', h1⟩; exact ⟨q', List.mem_append_left _ hq', h1⟩
  · rintro ⟨q', hq', h1, h2, h3⟩
    rcases List.mem_append.1 hq' with h' | h'
    · exact ⟨q', h', h1, h2, h3⟩
    · rw [List.mem_singleton] at h'; subst h'; omega
theorem kd_saveG (r : Regs w 1021) : KD r (saveG r) :=
  kd_trans (kd_upd r _ _ (by unfold HD; decide)) (kd_upd _ _ _ (by unfold HD; decide))
theorem kd_spU (r : Regs w 1021) : KD r (spU (setLx r 990)) :=
  kd_trans (kd_setLx r 990) (kd_trans (kd_saveG _) (kd_trans (kd_setLx _ 0) (kd_setPh _ 3)))
theorem pgcnt_spU (r : Regs w 1021) : pgcnt (spU (setLx r 990)) = gcnt r := by
  simp (config := {decide := true}) only [pgcnt, gcnt, spU, saveG, setPh, setLx, Function.update_apply,
    if_true, if_false]
theorem gcnt_lkU (r : Regs w 1021) : gcnt (lkU r) = gcnt r := by
  simp (config := {decide := true}) only [gcnt, lkU, setPh, setLx, setLv, Function.update_apply,
    if_false]
theorem lkU_op (r : Regs w 1021) : lkU r opR = r opR ∧ lkU r daR = r daR := by
  constructor <;>
  simp (config := {decide := true}) only [lkU, setPh, setLx, setLv, Function.update_apply, if_false]
theorem gcnt_entU (r : Regs w 1021) : gcnt (entU r) = gcnt r := by
  simp only [entU, setPh]
  rw [gcnt_setPc, gcnt_setMd, gcnt_upd _ _ _ (by decide) (by decide), gcnt_setDS,
    gcnt_upd _ _ _ (by decide) (by decide), gcnt_upd _ _ _ (by decide) (by decide),
    gcnt_upd _ _ _ (by decide) (by decide)]
section obA
open Headline.Rebuild Headline.WAccF Headline.WPre Headline.WIdealD Headline.WSeg Headline.Ghost Headline.GKey Headline.XLoop Headline.PProc Headline.PCorr
variable {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
theorem goodA (c nbB : ℕ) (H : HypA a Pb b (NL := NL) c nbB) (hcT : c < b.T)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodB a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c ω x) :
    GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c 0
      { ω with r := WOL.stA Pb A c ω.r }
      (cstep a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A) :: (preA a c).map liftH) x) := by
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hph, hok, hi, hipF, hLL, hg, hD, hS, hlg, hwt, hVL⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hg hD
  subst hx
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, -⟩ := hD
  have hw := H.ah.hw
  have hw1 : 1 ≤ w := one_le_w hw
  have hw2 : 1 < 2 ^ w := by have := Nat.one_lt_two_pow_iff.mpr (by omega : w ≠ 0); omega
  set S : ℕ → Trace := fun k => b.L.getD k [] with hSdef
  set enc := (A hh0).encode with henc
  set rI := setIn rh enc with hrI
  have hk1 : (enc 1).val < 2 ^ w - 1 := by
    have h1 : (enc 1).val = (A hh0).addr.val := by
      simp only [henc, Req.encode, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact val_ofNat (by have := (A hh0).addr.isLt; have := H.hNL; omega)
    rw [h1]; have := (A hh0).addr.isLt; have := H.hNL; omega
  have hrI1 : rI 1 = enc 1 := by simp [hrI, setIn]
  have hP0 : Access.P0 c rI := ⟨by rw [(disp_setIn rh enc).ph]; exact hph,
    by rw [hrI1]; omega, ok_of_disp (disp_setIn rh enc) hok⟩
  obtain ⟨⟨-, hokE⟩, hpcE, -⟩ := entU_props hw c rI hP0
  set sE := getDS (entU rI) with hsE
  have hsEk : sE.key = (enc 1).val := by rw [hsE, getDS_entU hw1, hrI1]
  set sg := seg S (a.pL c) sE mL i with hsg
  have hAR : AddrRun a.NP (a.pL c) sE mL := by
    rw [H.pL]; exact addrRun_of (lookupP_addr _ _ _ _ _ H.lv) H.NPb _ mL
  have hgE : gcnt (entU rI) ≤ sumLen b.L i := by
    rw [gcnt_entU, hrI, gcnt_setIn]; exact hg
  have hgk : gok a.SpP (a.CP c) (gcnt (entU rI)) sg = true := by
    rw [gok_eq_gokT, hsg, seg_traces]
    refine gokT_mono _ _ _ _ _ hgE ?_
    rw [hi, hipF]; exact H.gk
  obtain ⟨e1, e2, e3⟩ := ievl_preA a c S rI mh [] ds bh D mL i hDm hAR hgk
  have ecs : cstep a.NP a.hNP S (PIns.up (reqU A) :: (preA a c).map liftH) ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0, (ievl a.NP a.hNP (preA a c) (some (rI, mh, []), ds, bh) D S i).1),
        (ievl a.NP a.hNP (preA a c) (some (rI, mh, []), ds, bh) D S i).2.1, i + Dict.cnt (a.pL c)) := by
    simp only [cstep, ievl, cntQ, cntQ_liftH, e3]
    rw [show reqU A (hh0, (some (rh, mh, t), ds, bh)) = (hh0, (some (rI, mh, []), ds, bh)) from rfl, ievl_liftH]
  rw [ecs, e1]
  set r1 := dctl (a.pL c) (entU rI) sg with hr1
  set r2 := lkU r1 with hr2
  have hst : Stab r1 (entU rI) := (dctl_props (a.pL c) (entU rI) sg (by rw [hpcE]; simpa using H.ah.hlL)).1
  have hok1 : Ok c r1 := ok_of_disp (disp_of_stab hst) hokE
  have hI3 : I3 c 0 (spU (setLx r2 990)) := spU_props hw c r2 (lkU_props hw c r1 hok1)
  have hKD := kd_spU r2
  have hgs1 : getDS r1 = (lexec (a.pL c) sE mL).1 := getDS_dctl_seg hw1 S (a.pL c) (entU rI) mL i
    (H.ah.hIL _ (bd_getDS _))
  have hlk := rep_lookup b.lv (b.cDf c) b.bB (b.nEf c) nbB sE mL _ hRep H.nb
  rw [← H.pL] at hlk
  have had1 : r1 adR = enc 1 := by
    rw [hst adR (by decide) (by decide) (by decide) (by decide) (by decide), entU_ad, hrI1]
  have hop1 : r1 opR = enc 0 := by
    rw [hst opR (by decide) (by decide) (by decide) (by decide) (by decide), entU_op]; simp [hrI, setIn]
  have hda1 : r1 daR = enc 2 := by
    rw [hst daR (by decide) (by decide) (by decide) (by decide) (by decide), entU_da]; simp [hrI, setIn]
  have hres : (getDS r1).res = List.find? (fk (r1 adR).val) (((fun r => r) ω.r : WOL.WR w).V ++ arr mL b.bB (b.nEf c)) := by
    rw [hgs1, hlk.2, hsEk, had1]
  obtain ⟨hLI, hlv0⟩ := linv_lkU hw2 r1 hres (by rw [had1]; exact hk1)
  obtain ⟨a1, a2, -, -, a5, a6, -⟩ := lkU_regs r1
  obtain ⟨k1, k2, k3, -, -, -⟩ := kd_lvOf hKD
  have hBnf : ∀ e ∈ arr mL b.bB (b.nEf c), key e = (enc 1).val → tagSt (e 1) ≠ 0 :=
    fun e he hke => base_nonfresh H.hL8 hBok he (by rw [hke]; exact hk1)
  obtain ⟨hff, hfs⟩ := find_fresh (k := (enc 1).val) hVf hBnf
  have hfd : foundD (getDS r1) ↔ (List.find? (fk (enc 1).val) ω.r.V).isSome = true := by
    rw [← hff]; unfold foundD; rw [hres, had1]
  have hmem : ∀ y, ¬ (a.sbP ≤ y ∧ y < a.sbP + 990) → svMem a.sbP r2 mh 990 y = mh y := by
    intro y hy; simp only [svMem]; rw [if_neg hy]
  have hhh : hh0 = ω.r.h := hh
  refine ⟨spU (setLx r2 990), svMem a.sbP r2 mh 990, [] ++ (relT a.baseP (trs sg) ++ svTr a.sbP 990), _, _,
    rfl, hh, hcc, hI3, ?_, ?_, hLL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show i + Dict.cnt (a.pL c) = ω.r.ip + Pb.nL c
    rw [hi, H.nL]
  · show ω.r.ip + Pb.nL c = b.ipF c + Dict.cnt (a.pL c)
    rw [hipF, H.nL]
  · rw [pgcnt_spU, hr2, gcnt_lkU, sumLen_add]
    refine le_trans (gcnt_dctl_le _ _ _) ?_
    have e : (sg.map fun x => x.2.length).sum =
        (((List.range (Dict.cnt (a.pL c))).map fun k => b.L.getD (i + k) []).map List.length).sum := by
      rw [← seg_traces S (a.pL c) sE mL i, List.map_map]; rfl
    rw [e]; omega
  · show [] ++ (relT a.baseP (trs sg) ++ svTr a.sbP 990) =
      relT Pb.baseP (WOL.simSeg ω.r.L ω.r.ip (Pb.nL c)) ++ svTr Pb.sbP 990
    rw [List.nil_append, H.baseP, H.sbP, H.nL, hLL, ← hi, hsg, trs_seg]; rfl
  · rw [k2, hr2, a5]
    simp only [WOL.stA]
    rw [← hhh, ← henc, WOL.lkV, ← hfd]
    by_cases hf : foundD (getDS r1)
    · simp only [hf, if_true, iff_true]; exact val_ofNat hw2
    · simp only [hf, if_false, iff_false]; rw [val_ofNat (by omega)]; omega
  · rw [k3, hr2]
    simp only [WOL.stA]
    rw [← hhh, ← henc, WOL.lkV]
    obtain ⟨-, -, -, -, -, a6', -⟩ := lkU_regs r1
    rw [a6']
    cases hv : List.find? (fk (enc 1).val) ω.r.V with
    | none =>
      have : ¬ foundD (getDS r1) := by rw [hfd, hv]; simp
      simp only [this, if_false, Option.map_none, Option.getD_none]
    | some e =>
      have : foundD (getDS r1) := by rw [hfd, hv]; rfl
      simp only [this, if_true, Option.map_some, Option.getD_some]
      rw [hres, had1, hfs e hv]; rfl
  · rw [hKD opR (by unfold HD; decide), hr2, (lkU_op r1).1, hop1, henc, hhh]; rfl
  · rw [k1, hr2, a1, had1, henc, hhh]; rfl
  · rw [hKD daR (by unfold HD; decide), hr2, (lkU_op r1).2, hda1, henc, hhh]; rfl
  · refine ⟨mL, σ, St, fun j => by rw [e2 j, hlk.1], hRep, hVf, hBok, hSt, fun j hj hf => ?_, ?_⟩
    · exact markInv_snoc Pb _ _ _ _ _ (Nat.div_mul_le_self c b.P0) (hMk j hj hf)
    · exact linv_congr hKD (by rw [hI3.2.2.1, hlv0]) hLI
  · intro j hj hf _
    obtain ⟨y, hsl, hr, hm, hre, hbx⟩ := hS j hj hf hcT
    refine ⟨y, hsl, fun k hk => ?_, ?_, hre, hbx⟩
    · rw [hr k hk, hmem]
      intro hy; exact (H.sp j hj _ hy.1 hy.2).1 ⟨by omega, by have := k.isLt; omega⟩
    · rw [hm]; funext z; simp only [view]
      split_ifs with hz
      · rw [hmem]; intro hy; exact (H.sp j hj _ hy.1 hy.2).2 ⟨by omega, by omega⟩
      · rfl
  · refine ⟨fun q hq => ?_, hwt, ?_⟩
    · rcases List.mem_append.1 hq with h' | h'
      · exact Or.inl (hlg q h')
      · rw [List.mem_singleton] at h'
        right; rw [h', k1, hr2, a1, had1, henc, hhh]
    · have hadv : (spU (setLx r2 990) adR).val = ((A ω.r.h).encode 1).val := by
        rw [k1, hr2, a1, had1, henc, hhh]
      rw [hadv]
      exact vlA_of_vl hVL hlg rfl rfl
end obA
section obC
open Headline.Rebuild Headline.WAccF Headline.WPre Headline.WIdealD Headline.WSeg Headline.Ghost Headline.GKey Headline.XLoop Headline.PProc Headline.PCorr
theorem gcnt_riU (r : Regs w 1021) : gcnt (riU r) = pgcnt r := by
  simp only [riU, setPh]
  rw [gcnt_setPc, gcnt_setMd, gcnt_upd _ _ _ (by decide) (by decide), gcnt_setDS]
  simp (config := {decide := true}) only [gcnt, pgcnt, restoreG, Function.update_apply, if_true, if_false]
theorem pgcnt_ld (sb : ℕ) (r : Regs w 1021) (m : Mem w) : pgcnt (setLx (ldW sb r m 990) 990) = pgcnt r := by
  simp (config := {decide := true}) only [pgcnt, setLx, ldW, Function.update_apply, if_false]
theorem pgcnt_lvU (r : Regs w 1021) : pgcnt (lvU a r) = pgcnt r := by
  unfold lvU
  split_ifs <;> simp (config := {decide := true}) only [pgcnt, setLx, setPh, setLv, Function.update_apply, if_false]
theorem riU_an (r : Regs w 1021) : riU r anR = r anR := by
  simp only [riU, setPc, setMd, setPh]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    setDS_out _ _ _ (by right; decide)]
  simp (config := {decide := true}) only [restoreG, Function.update_apply, if_false]
end obC
section obB
open Headline.Rebuild Headline.WAccF Headline.WPre Headline.WIdealD Headline.WSeg Headline.Ghost Headline.GKey Headline.XLoop Headline.PProc Headline.PCorr Headline.Seg
variable {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
noncomputable def skipD (a : APar w) : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace :=
  fun r m => (lvU a r, m, [])
theorem pgcnt_setLv (r : Regs w 1021) (k : ℕ) : pgcnt (setLv r k) = pgcnt r := by
  simp (config := {decide := true}) only [pgcnt, setLv, Function.update_apply, if_false]
theorem setLv_op (r : Regs w 1021) (k : ℕ) : setLv r k opR = r opR ∧ setLv r k daR = r daR := by
  constructor <;> simp (config := {decide := true}) only [setLv, Function.update_apply, if_false]
theorem goodE (c j : ℕ) (hj : j < a.L) (hf : a.full c j = false) (hL8 : 8 * a.L ≤ 2 ^ w)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j ω x) :
    GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) ω
      (cstep a.NP a.hNP (fun k => b.L.getD k []) ([PIns.up (detU (skipD a))].map liftH) x) := by
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hip, hLL, hpg, ht, hfd, han, hop, had, hda, hD, hS, hlg⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hD
  subst hx
  have hj' : j + 1 < 2 ^ w := by omega
  have hlv : lvU a rh = setLv rh (j + 1) := lvU_empty a c j rh hI3 hj hf
  have ecs : cstep a.NP a.hNP (fun k => b.L.getD k []) ([PIns.up (detU (skipD a))].map liftH)
      ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0, (some (setLv rh (j + 1), mh, t ++ []), ds, bh)), D, i) := by
    rw [List.map_cons, List.map_nil]
    simp only [liftH]
    rw [cstep_up]
    simp only [cstep, ievl, cntQ, detU, skipD, Option.map, hlv, Nat.add_zero]
  rw [ecs]
  have hK := kd_setLv rh (j + 1)
  obtain ⟨a1, a2, a3, -, -, -⟩ := kd_lvOf hK
  obtain ⟨o1, o2⟩ := setLv_op rh (j + 1)
  have hI3' : I3 c (j + 1) (setLv rh (j + 1)) :=
    ⟨by rw [ph_setLv, hI3.1], by rw [lx_setLv, hI3.2.1], lv_set _ hj', ok_setLv _ _ hI3.2.2.2⟩
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, hLI⟩ := hD
  have hDV : DVInv a.L (a.full c) St (ω.r.V ++ arr mL b.bB (b.nEf c)) :=
    ⟨ω.r.V, _, σ, rfl, hVf, hBok⟩
  have hLI' : LInv (ω.r.V ++ arr mL b.bB (b.nEf c)) (setLv rh (j + 1)) := by
    have e := linv_skip hL8 hDV hLI (by rw [hI3.2.2.1]; exact hf) (by rw [hI3.2.2.1]; exact hj')
    rwa [hI3.2.2.1] at e
  refine ⟨setLv rh (j + 1), mh, t ++ [], ds, bh, rfl, hh, hcc, hI3', hi, hip, hLL,
    by rw [pgcnt_setLv]; exact hpg, by rw [List.append_nil]; exact ht, by rw [a2]; exact hfd,
    by rw [a3]; exact han, by rw [o1]; exact hop, by rw [a1]; exact had, by rw [o2]; exact hda,
    ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, hLI'⟩,
    fun j' hj'L hf' hor => hS j' hj'L hf' (by omega), by rw [a1]; exact hlg⟩
theorem dite_neg_parts {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
    {N : Machine w 1021} {O : Oracle w} {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {k : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo k)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo k) (h : ¬c) :
    (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).V = (d2 h).V ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).ν (d2 h).ν ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).prog (d2 h).prog := by
  rw [PFormD.dite_neg _ _ h]; exact PFormD.ofEq_prog _ _
theorem dite_neg_goal {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
    {N : Machine w 1021} {O : Oracle w} {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {k : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo k)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo k) (h : ¬c) {V' : Type} {ν' : PMF V'}
    {prog' : V' → List (PIns (CS w) w)}
    (hV : (d2 h).V = V') (hν : HEq (d2 h).ν ν') (hp : HEq (d2 h).prog prog') :
    (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).V = V' ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).ν ν' ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).prog prog' := by
  obtain ⟨e1, e2, e3⟩ := dite_neg_parts (dec := dec) d1 d2 h
  exact ⟨e1.trans hV, e2.trans hν, e3.trans hp⟩
variable (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem sLev_emp (c j : ℕ) (hj : j < a.L) (hf : ¬ a.full c j = true) :
    (pfD_sLev a O hw fP fC hLw hcC c hlay j).V = Unit ∧
    HEq (pfD_sLev a O hw fP fC hLw hcC c hlay j).ν (PMF.pure ()) ∧
    HEq (pfD_sLev a O hw fP fC hLw hcC c hlay j).prog
      (fun _ : Unit => ([PIns.up (detU (skipD a))] : List (PIns (CS w) w))) := by
  unfold pfD_sLev
  rw [PFormD.dite_pos _ _ hj]
  simp only [id]
  dsimp only [PFormD.ofEq]
  exact dite_neg_goal _ _ hf rfl HEq.rfl HEq.rfl
theorem sLev_full (c j : ℕ) (hj : j < a.L) (hf : a.full c j = true) :
    (pfD_sLev a O hw fP fC hLw hcC c hlay j).V = (Unit × (Fin (fC j) → Tape.Coin (cLev a c j).M)) ∧
    HEq (pfD_sLev a O hw fP fC hLw hcC c hlay j).ν
      ((PMF.pure ()).bind fun u => (PMF.uniformOfFintype (Fin (fC j) → Tape.Coin (cLev a c j).M)).map
        fun v => (u, v)) ∧
    HEq (pfD_sLev a O hw fP fC hLw hcC c hlay j).prog
      (fun v : Unit × (Fin (fC j) → Tape.Coin (cLev a c j).M) =>
        ([PIns.up (detU (skipD a))] ++ [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU v.2)] :
          List (PIns (CS w) w))) := by
  unfold pfD_sLev
  rw [PFormD.dite_pos _ _ hj]
  simp only [id]
  dsimp only [PFormD.ofEq]
  exact dite_pos_goal _ _ hf rfl HEq.rfl HEq.rfl
end obB
end rel
end Headline.WRel
end
section
set_option autoImplicit false
namespace Headline.WRelF
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg Headline.Frame CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
section tape
variable {K : ℕ}
theorem detRun_tc (O : Oracle w) {M M' : Machine w K} {f f' : ℕ} (hM : M = M') (hf : f = f')
    (u : Fin f → Tape.Coin M) : Tape.detRun M O f u = Tape.detRun M' O f' (tc hM hf u) := by
  subst hM; subst hf; rfl
theorem map_tc {M M' : Machine w K} {f f' : ℕ} (hM : M = M') (hf : f = f') :
    (PMF.uniformOfFintype (Fin f → Tape.Coin M)).map (tc hM hf) =
      PMF.uniformOfFintype (Fin f' → Tape.Coin M') := by
  subst hM; subst hf; exact PMF.map_id _
theorem detRun_mem (M : Machine w K) (O : Oracle w) : ∀ (f : ℕ) (t : Fin f → Tape.Coin M)
    (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (tr : Trace),
    Tape.detRun M O f t r m = some (r', m', tr) → ∀ y, (∀ e ∈ tr, e.2 ≠ y) → m' y = m y
  | 0, _, _, _, _, _, _, h => by simp [Tape.detRun] at h
  | f + 1, t, r, m, r', m', tr, h => by
    intro y hy
    rw [Tape.detRun] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]
    · obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      subst e1 e2 e3
      exact detRun_mem M O f _ _ m _ _ _ hz y fun e he => hy e (List.mem_cons_of_mem _ he)
    · rename_i a v nx _
      obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      subst e1 e2 e3
      have hya : a ≠ y := hy (true, a) (List.mem_cons_self ..)
      rw [detRun_mem M O f _ _ _ _ _ _ hz y fun e he => hy e (List.mem_cons_of_mem _ he),
        Function.update_of_ne (Ne.symm hya)]
    · exact detRun_mem M O f _ _ m _ _ _ h y hy
    · exact detRun_mem M O f _ _ m _ _ _ h y hy
end tape
section regs
variable (a : APar w) (c j : ℕ)
theorem answer_callOut (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ) :
    OblivHT.answer (callOut a c j r m ri k) = OblivHT.answer ri := by
  have e : ∀ i : Fin (1021 + 3), (hi : i.val < 2) → callOut a c j r m ri k i = ri ⟨i.val, by omega⟩ := by
    intro i hi
    have e1 : callOut a c j r m ri k = setLx (setLx (setPh (setG (ext (callIn a c j r m) ri)
        (gcnt (callIn a c j r m) + k)) 6) 0) 990 := rfl
    rw [e1]
    simp only [setLx, setPh, setG]
    rw [Function.update_of_ne (fun h => by rw [h] at hi; simp [lxR, cR] at hi),
      Function.update_of_ne (fun h => by rw [h] at hi; simp [lxR, cR] at hi),
      Function.update_of_ne (fun h => by rw [h] at hi; simp [phR, cR] at hi),
      Function.update_of_ne (fun h => by rw [h] at hi; simp [gHi, cR] at hi),
      Function.update_of_ne (fun h => by rw [h] at hi; simp [gLo, cR] at hi)]
    simp only [ext]; rw [dif_pos (by omega)]
  unfold OblivHT.answer
  rw [e 0 (by decide), e 1 (by decide)]
  rfl
theorem lvU_hi (r : Regs w 1021) (i : Fin (1021 + 3)) (h : 998 ≤ i.val) : lvU a r i = r i := by
  have p : i ≠ phR := fun e => by rw [e] at h; simp [phR, cR] at h
  have l : i ≠ lxR := fun e => by rw [e] at h; simp [lxR, cR] at h
  have v : i ≠ lvR := fun e => by rw [e] at h; simp [lvR, cR] at h
  unfold lvU
  split_ifs <;> simp only [setPh, setLv, setLx] <;>
    simp only [Function.update_of_ne p, Function.update_of_ne l, Function.update_of_ne v]
theorem callIn_hi (r : Regs w 1021) (m : Mem w) (i : Fin (1021 + 3)) (h : 998 ≤ i.val)
    (h2 : i ≠ gLo) (h3 : i ≠ gHi) : callIn a c j r m i = r i := by
  have p : i ≠ phR := fun e => by rw [e] at h; simp [phR, cR] at h
  have l : i ≠ lxR := fun e => by rw [e] at h; simp [lxR, cR] at h
  simp only [callIn, ldU, setG, setPh, setLx]
  rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne p]
  simp only [setIn]
  rw [dif_neg (by omega), Function.update_of_ne l]
  simp only [ldW]
  rw [if_neg (by omega), lvU_hi a r i h]
theorem callOut_hi (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ) (i : Fin (1021 + 3))
    (h : 998 ≤ i.val) (h2 : i ≠ gLo) (h3 : i ≠ gHi) : callOut a c j r m ri k i = r i := by
  have p : i ≠ phR := fun e => by rw [e] at h; simp [phR, cR] at h
  have l : i ≠ lxR := fun e => by rw [e] at h; simp [lxR, cR] at h
  have e1 : callOut a c j r m ri k = setLx (setLx (setPh (setG (ext (callIn a c j r m) ri)
      (gcnt (callIn a c j r m) + k)) 6) 0) 990 := rfl
  rw [e1]
  simp only [setLx, setPh, setG]
  rw [Function.update_of_ne l, Function.update_of_ne l, Function.update_of_ne p,
    Function.update_of_ne h3, Function.update_of_ne h2]
  simp only [ext]; rw [dif_neg (by omega)]
  exact callIn_hi a c j r m i h h2 h3
theorem svU_callOut_hi (r : Regs w 1021) (m : Mem w) (ri : Regs w 990) (k : ℕ) (hw : 1 < 2 ^ w)
    (i : Fin (1021 + 3)) (h : 998 ≤ i.val) (h2 : i ≠ gLo) (h3 : i ≠ gHi) (h4 : i ≠ fdR) (h5 : i ≠ anR) :
    svU (callOut a c j r m ri k) i = r i := by
  have p : i ≠ phR := fun e => by rw [e] at h; simp [phR, cR] at h
  have l : i ≠ lxR := fun e => by rw [e] at h; simp [lxR, cR] at h
  have v : i ≠ lvR := fun e => by rw [e] at h; simp [lvR, cR] at h
  simp only [svU, setPh, setLx, setLv]
  rw [Function.update_of_ne p, Function.update_of_ne l, Function.update_of_ne v,
    (ansL_cases _ hw).1 i h4 h5]
  exact callOut_hi a c j r m ri k i h h2 h3
theorem rd_setPh' (r : Regs w 1021) (k : ℕ) : rd hC9 (setPh r k) = rd hC9 r := by
  funext i
  simp only [rd, setPh]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; have := i.isLt; simp [phR, cR] at *; omega
theorem rd_setIn' (r : Regs w 1021) (x : Fin 3 → Word w) : rd hC9 (setIn r x) = setIn (rd hC9 r) x := by
  funext i
  simp only [rd, setIn, Fin.val_castLE]
theorem rd_callIn (r : Regs w 1021) (m : Mem w) (xr : Regs w 990)
    (hxr : ∀ k : Fin (990 + 3), 3 ≤ k.val → xr k = m (a.csb j + (k.val - 3))) :
    rd hC9 (callIn a c j r m) = setIn xr (cmdOf (setLx (ldW (a.csb j) (lvU a r) m 990) 990)) := by
  simp only [callIn, ldU]
  rw [rd_setG hC9 (le_refl 990), rd_setPh', rd_setIn']
  funext i
  simp only [setIn]
  split_ifs with hi
  · rfl
  rw [rd_setLx]
  simp only [rd, ldW, Fin.val_castLE]
  rw [if_pos ⟨by omega, by have := i.isLt; omega⟩, hxr i (by omega)]
end regs
section guardl
theorem rep_snoc_mem (L : List (Option (Word w))) (k : Word w) (h : some k ∈ L) :
    rep (L ++ [some k]) = true := by
  have hm : some k ∈ L.filter Option.isSome := List.mem_filter.2 ⟨h, rfl⟩
  have hn : ¬ (L.filter Option.isSome ++ [some k]).Nodup := by
    intro hn
    have h2 := List.nodup_append_comm.1 hn
    rw [List.singleton_append, List.nodup_cons] at h2
    exact h2.1 hm
  simp [rep, List.filter_append, hn]
theorem guardQ_of_norep (L : List (Option (Word w))) (q : Option (Word w)) (h : rep (L ++ [q]) = false) :
    Headline.Lazy.guardQ q L = q := by
  cases q with
  | none => rfl
  | some k =>
    show (if some k ∈ L then none else some k) = some k
    split_ifs with hk
    · rw [rep_snoc_mem L k hk] at h; cases h
    · rfl
theorem badX_false {m₁ m₂ : ℕ} {L : List (Option (Word w))} {S₁ : Fin m₁ → OblivHT.Elem w}
    {S₂ : Fin m₂ → OblivHT.Elem w} (h : badX L S₁ S₂ = false) : rep L = false ∧ KF S₁ ∧ KF S₂ := by
  unfold badX at h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem bt_inj {K r i j : ℕ} (hi : fullR K r i = true) (hj : fullR K r j = true) (h : bt K r i = bt K r j) :
    i = j := by
  rw [← (fullR_bt K r i hi).2.1, ← (fullR_bt K r j hj).2.1, h]
end guardl
section full
open Headline.WAccF Headline.WPre Headline.WIdealD Headline.Ghost Headline.GKey Headline.XLoop Headline.PCorr Headline.Seg OblivHT OblivHT2 Headline.DispC
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
theorem ext_suppX (c j : ℕ) (H : HypF0 a Pb b c j) (hn : bt b.KL (c / b.P0) j ∉ Pb.srcs c)
    (hT : c + 1 = b.T)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) ω x) :
    ∀ ω' ∈ (runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O [Ev.ext (bt b.KL (c / b.P0) j)] ω).support,
      Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) ω' ∨
        GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) ω' x := by
  intro ω' hω'
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have hX1 : 0 < bt b.KL (c / b.P0) j := (fullR_bt _ _ _ hfR).1
  simp only [runF, PMF.bind_pure] at hω'
  rw [stepF_tape (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) hX1 ω] at hω'
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω'
  simp only [evg]
  split
  · rename_i xs hsl
    split
    · left; left; rfl
    · rename_i mem3 te _ _ _
      by_cases hfl : (ω.flag || badX (ω.gl (bt b.KL (c / b.P0) j)) xs.S₁ xs.S₂) = true
      · left; right; exact hfl
      right
      obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hip, hLL, hpg, ht, hfd, han, hop, had, hda, hD, hS, hlg⟩ := hG
      obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, hLI⟩ := hD
      refine ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hip, hLL, hpg, ht, hfd, han, hop, had, hda,
        ⟨mL, σ, St, hDm, hRep, hVf, hBok, ?_, hMk, hLI⟩, ?_, hlg.1, ?_, hlg.2.2⟩
      · intro j' hj' hf' y hy
        by_cases hjj : bt b.KL (c / b.P0) j' = bt b.KL (c / b.P0) j
        · simp only [finW, hjj, Function.update_self] at hy; cases hy
        · simp only [finW, Function.update_of_ne hjj] at hy
          exact hSt j' hj' hf' y hy
      · intro j' hj' hf' hor
        have hj1 : j + 1 ≤ j' := by omega
        have hne : bt b.KL (c / b.P0) j' ≠ bt b.KL (c / b.P0) j := fun e => by
          have := bt_inj (by rw [← H.full]; exact hf') hfR e; omega
        obtain ⟨y, h1, h2, h3, h4, h5⟩ := hS j' hj' hf' hor
        exact ⟨y, by simp only [finW, Function.update_of_ne hne]; exact h1, h2, h3, h4, h5⟩
      · show (WOL.absorb Pb (bt b.KL (c / b.P0) j) ω.r _).wt = []
        have hn : bt b.KL (c / b.P0) j ∉ Pb.srcs ω.r.c := by
          rw [show ω.r.c = c from hcc]; exact hn
        exact (WOL.absorb_wt_nsrc (P := Pb) _ _ _ hn).trans hlg.2.1
  · right; exact hG
theorem lk_relX (c j X : ℕ) (H : HypF0 a Pb b c j) (hXd : bt b.KL (c / b.P0) j = X) (fC : ℕ → ℕ)
    (hM : M (X) = a.Mc c j) (hfu : fu (X) = fC j)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j ω x)
    (u : Fin (fu (X)) → Tape.Coin (M (X))) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) ∨
      BadXI (WPW Pb A n M fu Tl Sim κ mU mν mG) X (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) ∨
      WReach.OverXI (WPW Pb A n M fu Tl Sim κ mU mν mG) O X (a.cC j : ℝ) (a.cSp j) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) ∨
      (GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u)
          (cstep a.NP a.hNP (fun k => b.L.getD k [])
            (([PIns.up (detU (skipD a))] ++
              [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x) ∧
        (∀ rh' mh' t' ds' bh', ((cstep a.NP a.hNP (fun k => b.L.getD k [])
            (([PIns.up (detU (skipD a))] ++
              [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x)).1.2 = (some (rh', mh', t'), ds', bh') →
          SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) mh') ∧
        ∀ rh0 mh0 t0 ds0 bh0, x.1.2 = (some (rh0, mh0, t0), ds0, bh0) →
          ∀ j' < a.L, a.full c j' = true → j' ≠ j → SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' ω mh0 →
          ∀ rh' mh' t' ds' bh', ((cstep a.NP a.hNP (fun k => b.L.getD k [])
            (([PIns.up (detU (skipD a))] ++
              [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x)).1.2 = (some (rh', mh', t'), ds', bh') →
            SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (X)) ω u) mh') := by
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have hX1 : 0 < X := hXd ▸ (fullR_bt _ _ _ hfR).1
  have hX0 : ¬ X ≤ 0 := by omega
  have hw1 : 1 < 2 ^ w := by have := H.hw; omega
  have hjw : j + 1 < 2 ^ w := by have := H.hj; have := H.hL8; omega
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hip, hLL, hpg, ht, hfd, han, hop, had, hda, hD, hS, hlg⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hD
  subst hx
  obtain ⟨xs, hsl, hxr, hxm, hre, hbx⟩ := hS j H.hj H.hf (Or.inl le_rfl)
  rw [hXd] at hsl hre hbx
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, hLI⟩ := hD
  rcases hd : Tape.detRun ((WPW Pb A n M fu Tl Sim κ mU mν mG).M X) O ((WPW Pb A n M fu Tl Sim κ mU mν mG).fu X) u
      (setIn xs.r (lookupCmdX xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω))) xs.mem with _ | ⟨r', mem', tr⟩
  · left
    have ew : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk X) ω u = kill (WPW Pb A n M fu Tl Sim κ mU mν mG) ω := by
      simp only [evg, if_neg hX0, hsl, hd]
    rw [ew]; left; rfl
  have ew : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk X) ω u = lkR (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω xs r' mem' tr := by
    simp only [evg, if_neg hX0, hsl, hd]
  rw [ew]
  by_cases hrp : badX (ω.gl X ++ [WOL.qry X ω.r]) xs.S₁ xs.S₂ = true
  · right; left
    refine (Or.inr ⟨(⟨xs.tb, xs.S₁, xs.S₂, r', mem', xs.h ++ [(combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (answer r'), tr)]⟩ : WSys.XSt w 990 m₁ m₂), by simp only [lkR, Function.update_self], ?_⟩)
    simp only [lkR, Function.update_self]; exact hrp
  have hrp' : badX (ω.gl X ++ [WOL.qry X ω.r]) xs.S₁ xs.S₂ = false := by simpa using hrp
  obtain ⟨hrep, hK1, hK2⟩ := badX_false hrp'
  have hgq : gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω = WOL.qry X ω.r := guardQ_of_norep _ _ hrep
  have hDV : DVInv a.L (a.full c) St (ω.r.V ++ arr mL b.bB (b.nEf c)) := ⟨ω.r.V, _, σ, rfl, hVf, hBok⟩
  have hStj := hSt j H.hj H.hf xs (by rw [hXd]; exact hsl)
  have hcmd := cmd_level a c H.hL8 hDV j rh mh hI3 hLI H.hj H.hf
  rw [hStj] at hcmd
  have hq : qOf rh = WOL.qry X ω.r := by
    show qOf rh = WOL.qry X ω.r
    unfold qOf WOL.qry
    by_cases hf' : ω.r.fnd = true
    · rw [if_pos (hfd.2 hf'), if_pos hf']
    · rw [if_neg (fun h => hf' (hfd.1 h)), if_neg hf', had]
  have hstart : setIn xs.r (lookupCmdX xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω)) = rd hC9 (callIn a c j rh mh) := by
    rw [rd_callIn a c j rh mh xs.r hxr, hcmd, hq, hgq]
  have hdc : Tape.detRun (a.Mc c j) O (fC j) (tc hM hfu u) (rd hC9 (callIn a c j rh mh))
      (view (a.cbase j) (a.cSp j) mh) = some (r', mem', tr) := by
    rw [← hstart, ← hxm, ← detRun_tc O hM hfu u]; exact hd
  have hsup : some (r', mem', tr) ∈
      (((M X)).run O ((fu X)) (setIn xs.r (lookupCmdX xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω))) xs.mem).support := by
    rw [Tape.run_tape]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨u, PMF.mem_support_uniformOfFintype u, hd⟩
  have hre' := WReach.reach_lk (WPW Pb A n M fu Tl Sim κ mU mν mG) O X xs hre (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) r' mem' tr hsup
  by_cases hgd : (∀ e ∈ tr, e.2 < a.cSp j) ∧ tr.length ≤ a.cC j
  swap
  · right; right; left
    refine (Or.inr ⟨(⟨xs.tb, xs.S₁, xs.S₂, r', mem', xs.h ++ [(combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (answer r'), tr)]⟩ : WSys.XSt w 990 m₁ m₂), by simp only [lkR, Function.update_self], hre', ?_⟩)
    by_cases h1 : tr.length ≤ a.cC j
    · have h2 : ¬ ∀ e ∈ tr, e.2 < a.cSp j := fun h => hgd ⟨h, h1⟩
      push Not at h2
      obtain ⟨e, he, he2⟩ := h2
      exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), e, he, he2⟩
    · refine Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      push Not at h1
      exact_mod_cast h1
  right; right; right
  have g0 : gcnt (callIn a c j rh mh) = 0 := by
    simp only [callIn, ldU]; exact gcnt_setG _ 0 (by positivity)
  have ecc : ccD O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u) (lvU a rh) mh =
      some (svU (callOut a c j rh mh r' tr.length),
        svMem (a.csb j) (gpost (cLev a c j) (callIn a c j rh mh) r' tr.length)
          (merge (a.cbase j) (a.cSp j) mh mem') 990,
        ldTr (a.csb j) 990 ++ (relT (a.cbase j) tr ++ svTr (a.csb j) 990)) := by
    have e1 : ldU (setLx (ldW (a.csb j) (lvU a rh) mh 990) 990) = callIn a c j rh mh := rfl
    have hdc' : Tape.detRun (cLev a c j).M O (fC j) (tc hM hfu u) (rd hC9 (callIn a c j rh mh))
        (view (cLev a c j).base (cLev a c j).Sp mh) = some (r', mem', tr) := hdc
    simp only [ccD, e1, hdc']
    rw [if_pos ⟨hgd.1, by rw [g0, Nat.zero_add]; exact hgd.2⟩]
    rfl
  have ecs : cstep a.NP a.hNP (fun k => b.L.getD k [])
      (([PIns.up (detU (skipD a))] ++
        [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH)
      ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0, (some (svU (callOut a c j rh mh r' tr.length),
        svMem (a.csb j) (gpost (cLev a c j) (callIn a c j rh mh) r' tr.length)
          (merge (a.cbase j) (a.cSp j) mh mem') 990,
        (t ++ []) ++ (ldTr (a.csb j) 990 ++ (relT (a.cbase j) tr ++ svTr (a.csb j) 990))), ds, bh)), D, i) := by
    simp only [List.singleton_append, List.map_cons, List.map_nil, liftH, cstep_up, cstep_nil]
    simp only [detU, skipD, ccU, Option.map_some, Option.bind_some, ecc]
  rw [ecs]
  set mN := svMem (a.csb j) (gpost (cLev a c j) (callIn a c j rh mh) r' tr.length)
    (merge (a.cbase j) (a.cSp j) mh mem') 990 with hmNd
  obtain ⟨hKs, hls⟩ := callOut_kd a c j rh mh r' tr.length hI3 H.hj H.hf
  obtain ⟨k1, k2, k3, -, -, -⟩ := kd_lvOf hKs
  set s := callOut a c j rh mh r' tr.length with hs
  have fr : ∀ i : Fin (1021 + 3), 998 ≤ i.val → i ≠ gLo → i ≠ gHi → i ≠ fdR → i ≠ anR → svU s i = rh i :=
    svU_callOut_hi a c j rh mh r' tr.length hw1
  have hLs : LInv (ω.r.V ++ arr mL b.bB (b.nEf c)) s := linv_congr hKs hls hLI
  obtain ⟨hLI', hlv'⟩ := linv_svU H.hL8 hw1 hDV hLs (by rw [hls, hI3.2.2.1]; exact hjw)
  have efd : svU s fdR = ansL s fdR := by
    simp only [svU, setPh, setLx, setLv]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have ean : svU s anR = ansL s anR := by
    simp only [svU, setPh, setLx, setLv]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have hok : Ok c (svU s) := by
    obtain ⟨hd0, hc0⟩ := hI3.2.2.2
    refine ⟨?_, ?_⟩
    · unfold IsDead; rw [fr deadR (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hd0
    · unfold ctrOf
      rw [fr ctHi (by decide) (by decide) (by decide) (by decide) (by decide),
        fr ctLo (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hc0
  have hI3' : I3 c (j + 1) (svU s) := by
    refine ⟨ph_setPh _ (by have := H.hw; omega), ?_, by rw [hlv', hls, hI3.2.2.1], hok⟩
    show lxOf (setPh (setLx (setLv (ansL s) (lvOf s + 1)) 0) 3) = 0
    rw [lx_setPh, lx_setLx']
  have hlay1 := H.lay.1 j
  have hfr : ∀ y, (y < a.csb j ∨ a.cbase j + a.cSp j ≤ y) → mN y = mh y := by
    intro y hy
    rw [hmNd, svMem_out _ _ _ _ (by omega)]
    simp only [merge]; rw [if_neg (by omega)]
  have hneX : ∀ j', j' < a.L → a.full c j' = true → j' ≠ j → bt b.KL (c / b.P0) j' ≠ X := by
    intro j' _ hf' hne e
    rw [← hXd] at e
    exact hne (bt_inj (by rw [← H.full]; exact hf') hfR e)
  have hans : ¬ (rh fdR).val = 1 →
      ansOf (ansL s) = combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (OblivHT.answer r') := by
    intro hnf
    have e := ans_level a c H.hL8 hw1 hDV j rh mh r' tr.length hI3 hLI H.hj H.hf hnf
      (by rw [hStj]; exact hK1) (by rw [hStj]; exact hK2)
    rw [hStj, answer_callOut] at e
    rw [e, hgq, ← hq]
    unfold qOf; rw [if_neg hnf]
  have hSj : SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j (lkR (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω xs r' mem' tr) mN := by
    refine ⟨⟨xs.tb, xs.S₁, xs.S₂, r', mem', xs.h ++ [(combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (OblivHT.answer r'), tr)]⟩, by rw [hXd]; simp only [lkR, Function.update_self], ?_, ?_, by rw [hXd]; exact hre',
      by rw [hXd]; simp only [lkR, Function.update_self]; exact hrp'⟩
    · intro k hk
      have hk2 := k.isLt
      show r' k = mN (a.csb j + (k.val - 3))
      rw [hmNd]
      simp only [svMem]
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
      have hw' : (wI (k.val - 3)).val = k.val := by rw [wI_val (by omega)]; omega
      simp only [gpost, cLev, setLx, setPh, setG]
      rw [Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [lxR, cR] at e; omega),
        Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [phR, cR] at e; omega),
        Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [gHi, cR] at e; omega),
        Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [gLo, cR] at e; omega)]
      simp only [ext]
      rw [dif_pos (by rw [hw']; omega)]
      congr 1; exact Fin.ext hw'.symm
    · show mem' = view (a.cbase j) (a.cSp j) mN
      funext y
      simp only [view]
      split_ifs with hy
      · rw [hmNd, svMem_out _ _ _ _ (by omega)]
        simp only [merge]
        rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
      · rw [detRun_mem (a.Mc c j) O (fC j) (tc hM hfu u) _ _ r' mem' tr hdc y
          (fun e he => by have := hgd.1 e he; omega)]
        simp only [view]; rw [if_neg hy]
  have hSo : ∀ j' < a.L, a.full c j' = true → j' ≠ j → SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' ω mh →
      SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' (lkR (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω xs r' mem' tr) mN := by
    intro j' hj' hf' hjj hSj'
    have hne := hneX j' hj' hf' hjj
    obtain ⟨y, h1, h2, h3, h4, h5⟩ := hSj'
    refine ⟨y, by simp only [lkR, Function.update_of_ne hne]; exact h1, fun k hk => ?_, ?_, h4,
      by simp only [lkR, Function.update_of_ne hne]; exact h5⟩
    · rw [h2 k hk]
      exact (hfr _ (H.lay.2 j' j hjj _ (by omega) (by have := H.lay.1 j'; have := k.isLt; omega))).symm
    · rw [h3]; funext z; simp only [view]; split_ifs with hz
      · exact (hfr _ (H.lay.2 j' j hjj _ (by have := H.lay.1 j'; omega) (by omega))).symm
      · rfl
  refine ⟨?_, fun rh' mh' t' ds' bh' e => ?_,
    fun rh0 mh0 t0 ds0 bh0 e0 j' hj' hf' hjj hS' rh' mh' t' ds' bh' e => ?_⟩
  rotate_left
  · simp only [Prod.mk.injEq, Option.some.injEq] at e
    rw [← e.1.2.1]; exact hSj
  · simp only [Prod.mk.injEq, Option.some.injEq] at e e0
    rw [← e.1.2.1]; rw [← e0.1.2.1] at hS'; exact hSo j' hj' hf' hjj hS'
  refine ⟨svU s, mN, (t ++ []) ++ (ldTr (a.csb j) 990 ++ (relT (a.cbase j) tr ++ svTr (a.csb j) 990)), ds, bh,
    rfl, hh, hcc, hI3', hi, hip, hLL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pgcnt
    rw [fr pgHi (by decide) (by decide) (by decide) (by decide) (by decide),
      fr pgLo (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hpg
  · show _ = ω.r.tr ++ (ldTr (Pb.csb (Pb.lvl X)) 990 ++ (relT (Pb.cbase (Pb.lvl X)) tr ++
      svTr (Pb.csb (Pb.lvl X)) 990))
    rw [← hXd, H.lvl, H.csb, H.cbase, ht, List.append_nil]
  · show (svU s fdR).val = 1 ↔
      (ω.r.fnd || (combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (OblivHT.answer r')).isSome) = true
    rw [efd]
    by_cases hf' : ω.r.fnd = true
    · have h1 : (rh fdR).val = 1 := hfd.2 hf'
      have hA : ansL s = s := by unfold ansL; rw [if_pos (by rw [k2]; exact h1)]
      rw [hA, k2, hf']; simp [h1]
    · have hnf : ¬ (rh fdR).val = 1 := fun h => hf' (hfd.1 h)
      rw [← hans hnf]
      simp only [Bool.not_eq_true] at hf'
      rw [hf', Bool.false_or]
      unfold ansOf
      split_ifs with h <;> simp [h]
  · show svU s anR = (if ω.r.fnd then ω.r.an else
      (combAnswer xs.S₁ xs.S₂ (gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω) (OblivHT.answer r')).getD ω.r.an)
    rw [ean]
    by_cases hf' : ω.r.fnd = true
    · have h1 : (rh fdR).val = 1 := hfd.2 hf'
      have hA : ansL s = s := by unfold ansL; rw [if_pos (by rw [k2]; exact h1)]
      rw [hA, k3, if_pos hf', han]
    · have hnf : ¬ (rh fdR).val = 1 := fun h => hf' (hfd.1 h)
      rw [if_neg hf', ← hans hnf]
      rcases (ansL_cases s hw1).2 with h | ⟨he, hn, -, -⟩
      · unfold ansOf; rw [if_pos h]; rfl
      · unfold ansOf; rw [if_neg (by rw [he]; exact hn), he, k3, han]; rfl
  · exact (fr opR (by decide) (by decide) (by decide) (by decide) (by decide)).trans hop
  · exact (fr adR (by decide) (by decide) (by decide) (by decide) (by decide)).trans had
  · exact (fr daR (by decide) (by decide) (by decide) (by decide) (by decide)).trans hda
  · refine ⟨mL, σ, St, hDm, hRep, hVf, hBok, ?_, hMk, hLI'⟩
    intro j' hj' hf' y hy
    by_cases hjj : j' = j
    · rw [hjj, hXd] at hy
      simp only [lkR, Function.update_self, Slot.real.injEq] at hy
      rw [hjj, ← hy]; exact hStj
    · have hy' : ω.sl (bt b.KL (c / b.P0) j') = .real y := by
        simpa only [lkR, Function.update_of_ne (hneX j' hj' hf' hjj)] using hy
      exact hSt j' hj' hf' y hy'
  · intro j' hj' hf' hor
    by_cases hjj : j' = j
    · rw [hjj]; exact hSj
    · exact hSo j' hj' hf' hjj (hS j' hj' hf' (by omega))
  · refine ⟨fun q hq => ?_, hlg.2.1, ?_⟩
    · rw [fr adR (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hlg.1 q hq
    · rw [fr adR (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hlg.2.2
end full
end Headline.WRelF
end
section
set_option autoImplicit false
namespace Headline.PData
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access Headline.BCall Headline.RSeg Headline.Rebuild Headline.PProc Headline.PForm Headline.PRun
variable {w : ℕ}
section bridge
variable {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP} {N : Machine w 1021}
  {O : Oracle w}
noncomputable def toDD {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d : PFormD bP SpP sbP MP fP NP hNP S mi mo n) : DD w := ⟨d.V, d.ν, d.prog⟩
theorem toDD_dite {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) :
    toDD (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo n d1 d2) =
      @dite _ c dec (fun h => toDD (d1 h)) (fun h => toDD (d2 h)) := by
  by_cases h : c
  · rw [PFormD.dite_pos _ _ h]; show toDD (d1 h) = _; rw [dif_pos h]
  · rw [PFormD.dite_neg _ _ h]; show toDD (d2 h) = _; rw [dif_neg h]
theorem toDD_chain (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md 0) :
    ∀ n, toDD (PFormD.chain bP SpP sbP MP fP NP hNP I s md hI h n) = ddChain (fun j => toDD (h j)) n
  | 0 => rfl
  | n + 1 => by
    show ddComp (toDD (PFormD.chain bP SpP sbP MP fP NP hNP I s md hI h n)) (toDD (h n)) = _
    rw [toDD_chain I s md hI h n]; rfl
theorem toDD_chainN (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j)) :
    ∀ k, toDD (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k) = ddChain (fun j => toDD (h j)) k
  | 0 => rfl
  | k + 1 => by
    show ddComp (toDD (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k)) (toDD (h k)) = _
    rw [toDD_chainN I s md hI n h k]; rfl
theorem toDD_chainN' (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j))
    (k : ℕ) : (⟨(PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).V,
      (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).ν,
      (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).prog⟩ : DD w) = ddChain (fun j => toDD (h j)) k :=
  toDD_chainN I s md hI n h k
end bridge
section loopB
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
theorem toDD_loop (hPhi : ∀ r r', PForm.HiEq r r' → InP r → InP r') (hG : ∀ j < n, GAv bP SpP sbP (g j)) :
    toDD (PFormD.loop bP SpP sbP MP fP NP hNP hdis N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI hPhi hG) =
      ddLoop bP SpP C q g n := by
  dsimp only [PFormD.loop, toDD, PFormD.congr, PFormD.cnt_eq]
  rw [toDD_chainN']
  unfold ddLoop
  congr 1; funext j
  refine (toDD_dite _ _).trans ?_
  split_ifs <;> rfl
end loopB
section instA
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem toDD_sLev (j : ℕ) : toDD (pfD_sLev a O hw fP fC hLw hcC c hlay j) = ddLev a O fC c j := by
  refine (toDD_dite _ _).trans ?_
  unfold ddLev
  by_cases hj : j < a.L
  · rw [dif_pos hj, if_pos hj]
    refine (toDD_dite _ _).trans ?_
    by_cases hf : a.full c j = true
    · rw [dif_pos hf, if_pos hf]; rfl
    · rw [dif_neg hf, if_neg hf]; rfl
  · rw [dif_neg hj, if_neg hj]; rfl
theorem toDD_sLoop : toDD (pfD_sLoop a O hw fP fC hLw hcC c hlay) = ddLoopL a O fC c := by
  calc toDD (pfD_sLoop a O hw fP fC hLw hcC c hlay)
      = ddComp (toDD (PFormD.chain _ _ _ _ _ _ _ (I3 c) (sLev a O hw fC hLw hcC c) .spl (qi_I3 a c _)
          (pfD_sLev a O hw fP fC hLw hcC c hlay) a.L)) (ddSkip (lvU a)) := rfl
    _ = _ := by
      rw [toDD_chain]
      unfold ddLoopL
      congr 2
      funext j
      exact toDD_sLev a O hw fP fC hLw hcC c hlay j
theorem toDD_accS (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s) :
    toDD (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII) = ddAccS a O fC c := by
  calc toDD (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII)
      = ddAccSL a c (toDD (pfD_sLoop a O hw fP fC hLw hcC c hlay)) := rfl
    _ = _ := by rw [toDD_sLoop]; rfl
theorem toDD_accF (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
    (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
    (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
    (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
    (hdue : a.due (c + 1) = false) :
    toDD (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue) = ddAccF a O fC c := by
  calc toDD (pfD_accF a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII hdue)
      = ddComp (toDD (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII))
          (ddComp (ddSkip (dueU a)) (ddSkip ansU)) := rfl
    _ = _ := by rw [toDD_accS]; rfl
end instA
section instR
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem toDD_sLevX (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c j : ℕ) :
    toDD (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j) = ddLevX a p O fE c j := by
  refine (toDD_dite _ _).trans ?_
  unfold ddLevX
  by_cases hj : j < a.L
  · rw [dif_pos hj, if_pos hj]
    refine (toDD_dite _ _).trans ?_
    by_cases hx : p.xl c j = true
    · rw [dif_pos hx, if_pos hx]; rfl
    · rw [dif_neg hx, if_neg hx]; rfl
  · rw [dif_neg hj, if_neg hj]; rfl
theorem toDD_sXl (c : ℕ) (hnX : p.nX < 2 ^ w) (hCX : p.CX c < 2 ^ w * 2 ^ w)
    (hxo : ∀ j < p.nX, Av a (p.xout + j)) :
    toDD (pfD_sXl a p O hw fP hdis c hnX hCX hxo) = ddLoop a.baseP a.SpP (p.CX c) (qX p.xa0) (gX p.xout) p.nX :=
  by refine toDD_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
     all_goals first | exact inL_hi 12 c | exact fun j hj => hxo j hj
theorem toDD_sBl (c : ℕ) (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w)
    (hsr : ∀ j < p.nB c + 1, Av a (p.src + j)) :
    toDD (pfD_sBl a p O hw fP hdis c hnB hCB hsr) =
      ddLoop a.baseP a.SpP (p.CB c) (qB p.bB) (gB p.src) (p.nB c + 1) :=
  by refine toDD_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
     all_goals first | exact inL_hi 27 c | exact fun j hj => hsr j hj
end instR
section instW
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem toDD_rbS (c : ℕ) (H : RHyp a p c) (HL : RLay a p c) :
    toDD (pfD_rbS a p O fP fB fE hdis hlay c H HL) = ddRb a p O fB fE c := by
  calc toDD (pfD_rbS a p O fP fB fE hdis hlay c H HL)
      = ddRbL a p O fB c (toDD (pfD_sXl a p O H.hw fP hdis c H.hnX H.hCX HL.xo))
          (toDD (PFormD.chain _ _ _ _ _ _ _ (I16 c) (sLevX a p O H.hw fE H.hLw H.hcCE c) .spl
            (fun j => qi_I16 a _ c j) (pfD_sLevX a p O H.hw fP hlay fE H.hLw H.hcCE c) a.L))
          (toDD (pfD_sBl a p O H.hw fP hdis c H.hnB H.hCB HL.sr)) := rfl
    _ = _ := by
      rw [toDD_sXl, toDD_sBl, toDD_chain]
      unfold ddRb
      congr 2
      funext j
      exact toDD_sLevX a p O H.hw fP hlay fE H.hLw H.hcCE c j
theorem toDD_accR (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hdue : a.due (c + 1) = true)
    (HL : RLay a p (c + 1)) :
    toDD (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hdue HL) = ddAccR a p O fB fE fC c := by
  calc toDD (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hdue HL)
      = ddComp (toDD (pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII))
          (ddComp (ddSkip (dueU (withR a p))) (ddComp (toDD (pfD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL))
            (ddSkip ansU))) := rfl
    _ = _ := congrArg₂ (fun X Y => ddComp X (ddComp (ddSkip (dueU (withR a p))) (ddComp Y (ddSkip ansU))))
        (toDD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII)
        (toDD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL)
variable (HL : ∀ c, a.due c = true → RLay a p c)
theorem toDD_accFam (c : ℕ) : toDD (pfD_accFam a p fP fB fE fC hdis hlay HL O c) = ddAcc a p O fB fE fC c := by
  refine (toDD_dite _ _).trans ?_
  unfold ddAcc
  by_cases h : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1))
  · rw [dif_pos h, if_pos h]
    refine (toDD_dite _ _).trans ?_
    by_cases hd : a.due (c + 1) = true
    · rw [dif_pos hd, if_pos hd]
      exact toDD_accR a p O fP fB fE fC hdis hlay c h.1 (h.2 hd) hd (HL (c + 1) hd)
    · rw [dif_neg hd, if_neg hd]
      exact toDD_accF (withR a p) O h.1.hw fP fC h.1.hLw h.1.hcC c hdis hlay h.1.hc h.1.hCP h.1.hlL h.1.hlI
        h.1.hIL h.1.hII _
  · rw [dif_neg h, if_neg h]; rfl
theorem accM_eq (c : ℕ) :
    (⟨VAcc a p fP fB fE fC hdis hlay HL O c, νAcc a p fP fB fE fC hdis hlay HL O c,
      progAcc a p fP fB fE fC hdis hlay HL O c⟩ : DD w) = ddAcc a p O fB fE fC c :=
  toDD_accFam a p O fP fB fE fC hdis hlay HL c
theorem accM_transfer
    (Φ : (V : ℕ → Type) → (∀ c, PMF (V c)) → (∀ c, V c → List (PIns (CS w) w)) → Prop)
    (h : Φ (VAcc a p fP fB fE fC hdis hlay HL O) (νAcc a p fP fB fE fC hdis hlay HL O)
      (progAcc a p fP fB fE fC hdis hlay HL O)) :
    Φ (VAccM a p O fB fE fC) (νAccM a p O fB fE fC) (progAccM a p O fB fE fC) := by
  have key : ∀ F : ℕ → DD w, F = ddAcc a p O fB fE fC →
      Φ (fun c => (F c).1) (fun c => (F c).2.1) (fun c => (F c).2.2) →
        Φ (VAccM a p O fB fE fC) (νAccM a p O fB fE fC) (progAccM a p O fB fE fC) := by
    rintro F rfl hF; exact hF
  exact key _ (funext (accM_eq a p O fP fB fE fC hdis hlay HL)) h
end instW
end Headline.PData
end
section
set_option autoImplicit false
namespace Headline.WRelR2
open OblivRAM OblivRAMLib Headline.Access Headline.Rebuild Headline.PRun Headline.PForm Headline.WAccF
section couple
open Classical
theorem cp_map {A B A' B' : Type} (μ : PMF A) (ν : PMF B) (f : A → A') (g : B → B') :
    cp (μ.map f) (ν.map g) = (cp μ ν).map (Prod.map f g) := by
  simp only [cp, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  rfl
theorem cp_map_fst {A B : Type} (μ : PMF A) (ν : PMF B) : (cp μ ν).map Prod.fst = μ := by
  simp only [cp, PMF.map_bind, PMF.map_comp]
  conv_rhs => rw [← PMF.bind_pure μ]
  congr 1; funext a
  exact PMF.map_const _ _
end couple
section rdata
variable {w : ℕ} (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (c : ℕ) (H : RHyp a p c) (HL : RLay a p c)
noncomputable abbrev dX := PFormD.chain a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (I16 c) _ .spl
  (fun j => qi_I16 a _ c j) (pfD_sLevX a p O H.hw fP hlay fE H.hLw H.hcCE c) a.L
theorem rbS_prog (v : (pfD_rbS a p O fP fB fE hdis hlay c H HL).V) :
    (pfD_rbS a p O fP fB fE hdis hlay c H HL).prog v =
      (pfD_sEntR a p O H.hw fP c).prog v.1 ++
      ((pfD_sXl a p O H.hw fP hdis c H.hnX H.hCX HL.xo).prog v.2.1 ++
      ((pfD_sXe a p O H.hw fP c).prog v.2.2.1 ++
      ((pfD_sSpR a p O H.hw fP c hdis).prog v.2.2.2.1 ++
      ((pfD_sCA a p O H.hw fP c H.hA HL.gA).prog v.2.2.2.2.1 ++
      ((pfD_sCAe a p O H.hw fP c).prog v.2.2.2.2.2.1 ++
      ((dX a p O fP fE hlay c H).prog v.2.2.2.2.2.2.1 ++
      ((pfD_sXEnd a p O H.hw fP c).prog v.2.2.2.2.2.2.2.1 ++
      ((pfD_sCB a p O H.hw fP c H.hB HL.gB).prog v.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sCBe a p O H.hw fP c).prog v.2.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sBld a p O H.hw fP fB c H.hcCB HL.tj).prog v.2.2.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sCC a p O H.hw fP c H.hC HL.gC).prog v.2.2.2.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sCCe a p O H.hw fP c).prog v.2.2.2.2.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sZP a p O H.hw fP c hdis).prog v.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sBl a p O H.hw fP hdis c H.hnB H.hCB HL.sr).prog v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ++
      (pfD_sBe a p O H.hw fP c).prog v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))))) := rfl
end rdata
section world
open Headline.WOram Headline.WSched Headline.HSched Headline.WRelR
variable {Lab : Type} {P0 K : ℕ} (G : Glue Lab) (T : ℕ)
theorem acc_due {c : ℕ} (hd : due P0 (c + 1) = true) :
    acc P0 K G T c = envs (G.ga c) ++ lks P0 K G T c ++ envs (G.gb c) ++
      (envs (G.gc c) ++ Ev.mrg ((c + 1) / P0) :: Ev.bld ((c + 1) / P0) ::
        ((if c + 1 = T then [Ev.ext ((c + 1) / P0)] else []) ++ envs (G.gd c))) := by
  simp only [acc, rbd, if_pos hd]
theorem acc_tok (hP : 0 < P0) (c : ℕ) : ∀ e ∈ acc P0 K G T c, e.tok 0 := by
  intro e he
  simp only [acc, lks, rbd, List.mem_append, List.mem_flatMap, List.mem_range] at he
  rcases he with ((he | ⟨i, -, he⟩) | he) | he
  · simp only [envs, List.mem_map] at he; obtain ⟨l, -, rfl⟩ := he; trivial
  · simp only [lvl, List.mem_append] at he
    rcases he with he | he
    · simp only [envs, List.mem_map] at he; obtain ⟨l, -, rfl⟩ := he; trivial
    · split at he
      · rename_i hf
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · trivial
        · unfold extIf at he
          split at he
          · simp only [List.mem_singleton] at he; subst he
            exact (fullR_bt K _ _ hf).1
          · simp at he
      · simp at he
  · simp only [envs, List.mem_map] at he; obtain ⟨l, -, rfl⟩ := he; trivial
  · split at he
    · rename_i hd
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | rfl | he | he
      · simp only [envs, List.mem_map] at he; obtain ⟨l, -, rfl⟩ := he; trivial
      · trivial
      · trivial
      · split at he
        · simp only [List.mem_singleton] at he; subst he
          show 0 < (c + 1) / P0
          rw [div_due hP hd]; exact Nat.succ_pos _
        · simp at he
      · simp only [envs, List.mem_map] at he; obtain ⟨l, -, rfl⟩ := he; trivial
    · simp at he
end world
end Headline.WRelR2
end
section
set_option autoImplicit false
namespace Headline.WRelR3
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg Headline.Frame CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
section restore
open Classical
theorem rst_sl_of {m₁ m₂ : ℕ} (E : ℕ → Prop) (xs : ℕ → WSys.XSt w 990 m₁ m₂)
    (ω : WS w 990 m₁ m₂ (WOL.WR w)) {i : ℕ} (h : ¬ E i) : (rst E xs ω).sl i = ω.sl i := by
  simp only [rst, if_neg h]
theorem rst_sl_in {m₁ m₂ : ℕ} (E : ℕ → Prop) (xs : ℕ → WSys.XSt w 990 m₁ m₂)
    (ω : WS w 990 m₁ m₂ (WOL.WR w)) {i : ℕ} (h : E i) : (rst E xs ω).sl i = .real (xs i) := by
  simp only [rst, if_pos h]
variable {m₁ m₂ : ℕ} (Pb : WOL.Pub w) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
theorem rst_lk (E : ℕ → Prop) (xs : ℕ → WSys.XSt w 990 m₁ m₂) {X : ℕ} (hX0 : 0 < X) (hX : ¬ E X)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.lk X)) :
    evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk X) (rst E xs ω) u = rst E xs (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk X) ω u) := by
  have hs : (rst E xs ω).sl X = ω.sl X := rst_sl_of E xs ω hX
  have hg : gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X (rst E xs ω) = gq (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω := rfl
  simp only [evg, if_neg (by omega : ¬ X ≤ 0), hs]
  rcases h : ω.sl X with _ | x | _
  · rfl
  · simp only [hg]
    split
    · rfl
    · simp only [lkR, rst]
      congr 1
      funext i
      by_cases hi : i = X
      · subst hi; simp only [Function.update_self, if_neg hX]; rfl
      · simp only [Function.update_of_ne hi]
  · rfl
end restore
theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
section rel
open Classical OblivHT OblivHT2 Headline.WAccF Headline.WPre Headline.WIdealD Headline.Ghost Headline.GKey Headline.XLoop Headline.PCorr Headline.Seg Headline.DispC
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
theorem EL_succ (c j : ℕ) (xe : ℕ → Bool) (i : ℕ) :
    EL a b c (j + 1) xe i ↔
      EL a b c j xe i ∨ (a.full c j = true ∧ xe j = true ∧ bt b.KL (c / b.P0) j = i) := by
  constructor
  · rintro ⟨j', hj', h1, h2, h3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
    · exact Or.inl ⟨j', h, h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  · rintro (⟨j', hj', h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨j', by omega, h1, h2, h3⟩
    · exact ⟨j, by omega, h1, h2, h3⟩
def GoodLR (c j : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (x : CSt w a.NP) : Prop :=
  ∃ xs : ℕ → WSys.XSt w 990 m₁ m₂,
    GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c j (rst (EL a b c j xe) xs ω) x ∧
    (∀ j' < j, a.full c j' = true → xe j' = true →
      ExtD Pb O A n M fu Tl Sim κ mU mν mG (bt b.KL (c / b.P0) j') xs ue ω ∧
      ∀ rh mh t ds bh, x.1.2 = (some (rh, mh, t), ds, bh) →
        SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' (rst (EL a b c j xe) xs ω) mh) ∧
    ω.r.wt = WE a Pb b c j xe xs ω.r
theorem not_EL_self (c j : ℕ) (xe : ℕ → Bool) (H : HypF0 a Pb b c j) :
    ¬ EL a b c j xe (bt b.KL (c / b.P0) j) := by
  rintro ⟨j', hj', hf', -, he⟩
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have := bt_inj (by rw [← H.full]; exact hf') hfR he
  omega
theorem bt_ne (c j j' : ℕ) (H : HypF0 a Pb b c j) (hf' : a.full c j' = true) (hne : j' ≠ j) :
    bt b.KL (c / b.P0) j' ≠ bt b.KL (c / b.P0) j := fun e =>
  hne (bt_inj (by rw [← H.full]; exact hf') (by rw [← H.full]; exact H.hf) e)
theorem ext_early (c j : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (H : HypF0 a Pb b c j) (hxe : xe j = true) (hsrc : bt b.KL (c / b.P0) j ∈ Pb.srcs c)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) (xs : ℕ → WSys.XSt w 990 m₁ m₂)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c (j + 1) (rst (EL a b c j xe) xs ω) x)
    (hSj : ∀ rh mh t ds bh, x.1.2 = (some (rh, mh, t), ds, bh) →
      SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j (rst (EL a b c j xe) xs ω) mh)
    (hR : ∀ j' < j, a.full c j' = true → xe j' = true →
      ExtD Pb O A n M fu Tl Sim κ mU mν mG (bt b.KL (c / b.P0) j') xs ue ω ∧
      ∀ rh mh t ds bh, x.1.2 = (some (rh, mh, t), ds, bh) →
        SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' (rst (EL a b c j xe) xs ω) mh)
    (hW : ω.r.wt = WE a Pb b c j xe xs ω.r) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) ω (ue (bt b.KL (c / b.P0) j))) ∨
      GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c (j + 1) xe ue
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) ω (ue (bt b.KL (c / b.P0) j))) x := by
  set X := bt b.KL (c / b.P0) j with hXd
  have hXE : ¬ EL a b c j xe X := not_EL_self a Pb b c j xe H
  have hG' := hG
  obtain ⟨rh, mh, t, ds, bh, hx, -, hcc, -⟩ := hG'
  obtain ⟨y, hsl0, hyr, hym, hre, hbx⟩ := hSj rh mh t ds bh hx
  have hsl : ω.sl X = .real y := by rw [← rst_sl_of (EL a b c j xe) xs ω hXE]; exact hsl0
  rcases hd : Tape.detRun (M X) O (fu X) (ue X) (setIn y.r extractCmd) y.mem with _ | ⟨r3, mem3, te⟩
  · left; left
    have ew : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) ω (ue X) = kill (WPW Pb A n M fu Tl Sim κ mU mν mG) ω := by
      simp only [evg, hsl]; rw [show Tape.detRun ((WPW Pb A n M fu Tl Sim κ mU mν mG).M X) O ((WPW Pb A n M fu Tl Sim κ mU mν mG).fu X) (ue X) (setIn y.r extractCmd) y.mem
        = none from hd]
    rw [ew]; rfl
  have ew : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) ω (ue X) =
      finW (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω (y.tb, y.S₁, y.S₂, y.h, readArr (n X) mem3, te) := by
    simp only [evg, hsl]; rw [show Tape.detRun ((WPW Pb A n M fu Tl Sim κ mU mν mG).M X) O ((WPW Pb A n M fu Tl Sim κ mU mν mG).fu X) (ue X) (setIn y.r extractCmd) y.mem
        = some (r3, mem3, te) from hd]
    rfl
  rw [ew]
  by_cases hfl : (ω.flag || badX (ω.gl X) y.S₁ y.S₂) = true
  · left; right; exact hfl
  right
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfl
  set ω3 := finW (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω (y.tb, y.S₁, y.S₂, y.h, readArr (n X) mem3, te) with hω3
  set xs' := Function.update xs X y with hxs'
  have hEL : ∀ i, i ≠ X → (EL a b c (j + 1) xe i ↔ EL a b c j xe i) := by
    intro i hi
    rw [EL_succ]
    constructor
    · rintro (h | ⟨-, -, h⟩)
      · exact h
      · exact absurd h.symm hi
    · exact Or.inl
  have hELX : EL a b c (j + 1) xe X := (EL_succ a b c j xe X).2 (Or.inr ⟨H.hf, hxe, rfl⟩)
  have est : rst (EL a b c (j + 1) xe) xs' ω3 =
      { rst (EL a b c j xe) xs ω with
        out := ω3.out, flag := ω3.flag, r := { (rst (EL a b c j xe) xs ω).r with pend := ω3.r.pend } } := by
    simp only [rst, hω3, finW]
    congr 1
    funext i
    by_cases hi : i = X
    · rw [hi, if_pos hELX, if_neg hXE, hxs', Function.update_self, hsl]
    · rw [if_congr (hEL i hi) rfl rfl, hxs', Function.update_of_ne hi, Function.update_of_ne hi]
  refine ⟨xs', ?_, ?_, ?_⟩
  · rw [est]; exact hG
  · intro j' hj' hf' hxe'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | rfl
    · have hne : bt b.KL (c / b.P0) j' ≠ X := bt_ne a Pb b c j j' H hf' (by omega)
      obtain ⟨⟨h1, h2, r3', mem3', te', h3, h4, h5⟩, h6⟩ := hR j' hj'' hf' hxe'
      refine ⟨⟨?_, ?_, r3', mem3', te', ?_, ?_, ?_⟩, ?_⟩
      · show Function.update ω.sl X .emp _ = _; rw [Function.update_of_ne hne]; exact h1
      · show badX (ω.gl _) (xs' _).S₁ (xs' _).S₂ = false
        rw [hxs', Function.update_of_ne hne]; exact h2
      · rw [hxs', Function.update_of_ne hne]; exact h3
      · show Function.update ω.out X _ _ = _; rw [Function.update_of_ne hne]; exact h4
      · show Function.update ω.r.pend X _ _ = _; rw [Function.update_of_ne hne]; exact h5
      · intro rh' mh' t' ds' bh' hx'
        rw [est]; exact h6 rh' mh' t' ds' bh' hx'
    · refine ⟨⟨?_, ?_, r3, mem3, te, ?_, ?_, ?_⟩, ?_⟩
      · show Function.update ω.sl X .emp X = _; rw [Function.update_self]
      · show badX (ω.gl X) (xs' X).S₁ (xs' X).S₂ = false
        rw [hxs', Function.update_self]; exact hfl.2
      · rw [hxs', Function.update_self]; exact hd
      · show Function.update ω.out X _ X = _; rw [Function.update_self]; rfl
      · show Function.update ω.r.pend X _ X = _; rw [Function.update_self]
      · intro rh' mh' t' ds' bh' hx'
        rw [est]; exact hSj rh' mh' t' ds' bh' hx'
  · have hc : ω.r.c = c := hcc
    have hsrc' : X ∈ Pb.srcs ω.r.c := by rw [hc]; exact hsrc
    show (WOL.absorb Pb X ω.r _).wt = _
    rw [WOL.absorb_wt_src (P := Pb) _ _ _ hsrc', hW]
    unfold WE
    rw [List.range_succ, List.filter_append, List.flatMap_append]
    have hfj : (a.full c j && xe j) = true := by rw [H.hf, hxe]; rfl
    rw [List.filter_singleton, hfj, cond_true, List.flatMap_singleton]
    congr 1
    · refine flatMap_congr' fun j' hj' => ?_
      obtain ⟨hj'', hf'⟩ := List.mem_filter.1 hj'
      have hf'' : a.full c j' = true := by simp only [Bool.and_eq_true] at hf'; exact hf'.1
      have hne : bt b.KL (c / b.P0) j' ≠ X :=
        bt_ne a Pb b c j j' H hf'' (by have := List.mem_range.1 hj''; omega)
      rw [hxs', Function.update_of_ne hne]
      rfl
    · rw [hxs', Function.update_self]
      rfl
theorem extD_congr {X : ℕ} {xs : ℕ → WSys.XSt w 990 m₁ m₂} {ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)}
    {ω ω' : (WPW Pb A n M fu Tl Sim κ mU mν mG).St} (h : ExtD Pb O A n M fu Tl Sim κ mU mν mG X xs ue ω)
    (h1 : ω'.sl X = ω.sl X) (h2 : ω'.gl X = ω.gl X) (h3 : ω'.out X = ω.out X)
    (h4 : ω'.r.pend X = ω.r.pend X) : ExtD Pb O A n M fu Tl Sim κ mU mν mG X xs ue ω' := by
  obtain ⟨e1, e2, r3, mem3, te, e3, e4, e5⟩ := h
  exact ⟨h1.trans e1, by rw [h2]; exact e2, r3, mem3, te, e3, h3.trans e4, h4.trans e5⟩
theorem extD_lk {X X' : ℕ} (hX0 : 0 < X) (hne : X' ≠ X) {xs : ℕ → WSys.XSt w 990 m₁ m₂}
    {ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)} {ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St} (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.lk X))
    (h : ExtD Pb O A n M fu Tl Sim κ mU mν mG X' xs ue ω) :
    ExtD Pb O A n M fu Tl Sim κ mU mν mG X' xs ue (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk X) ω u) := by
  refine extD_congr Pb O A n M fu Tl Sim κ mU mν mG h ?_ ?_ ?_ ?_ <;>
  · simp only [evg, if_neg (by omega : ¬ X ≤ 0)]
    split
    · split
      · rfl
      · simp only [lkR, Function.update_of_ne hne]; try rfl
    · rfl
theorem lk_wt_lg {X : ℕ} (hX0 : 0 < X) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.lk X)) :
    (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk X) ω u).r.wt = ω.r.wt ∧ (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk X) ω u).r.lg = ω.r.lg := by
  simp only [evg, if_neg (by omega : ¬ X ≤ 0)]
  split
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem WE_lg (c j : ℕ) (xe : ℕ → Bool) (xs : ℕ → WSys.XSt w 990 m₁ m₂) {r r' : WOL.WR w}
    (h : r'.lg = r.lg) : WE a Pb b c j xe xs r' = WE a Pb b c j xe xs r := by
  unfold WE
  refine flatMap_congr' fun j' _ => ?_
  simp only [WOL.freshSt, WOL.staleW, h]
theorem badXI_rst {E : ℕ → Prop} {xs : ℕ → WSys.XSt w 990 m₁ m₂} {X : ℕ} (hX : ¬ E X) {ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St}
    (h : BadXI (WPW Pb A n M fu Tl Sim κ mU mν mG) X (rst E xs ω)) : BadXI (WPW Pb A n M fu Tl Sim κ mU mν mG) X ω := by
  rcases h with h | ⟨y, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨y, by rw [← rst_sl_of E xs ω hX]; exact h1, h2⟩
theorem overXI_rst {E : ℕ → Prop} {xs : ℕ → WSys.XSt w 990 m₁ m₂} {X : ℕ} (hX : ¬ E X) {ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St}
    {Cl : ℝ} {Sp : ℕ} (h : WReach.OverXI (WPW Pb A n M fu Tl Sim κ mU mν mG) O X Cl Sp (rst E xs ω)) : WReach.OverXI (WPW Pb A n M fu Tl Sim κ mU mν mG) O X Cl Sp ω := by
  rcases h with h | ⟨y, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨y, by rw [← rst_sl_of E xs ω hX]; exact h1, h2⟩
theorem evg_supp (e : Ev (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) (he : e.tok 0) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) e)
    (hu : u ∈ (evν (WPW Pb A n M fu Tl Sim κ mU mν mG) e).support) : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O e ω u ∈ (runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O [e] ω).support := by
  simp only [runF, PMF.bind_pure]
  rw [stepF_tape (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O e he ω]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨u, hu, rfl⟩
theorem doom_evg (e : Ev (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) (he : e.tok 0) (l : List (Ev (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab)) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) e)
    (hu : u ∈ (evν (WPW Pb A n M fu Tl Sim κ mU mν mG) e).support) (h : Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (e :: l) ω) : Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O l (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O e ω u) :=
  (doom_append (WPW Pb A n M fu Tl Sim κ mU mν mG) O [e] l ω).1 h _ (evg_supp Pb O A n M fu Tl Sim κ mU mν mG e he ω u hu)
theorem bad_evg (e : Ev (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) (he : e.tok 0) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) e)
    (hu : u ∈ (evν (WPW Pb A n M fu Tl Sim κ mU mν mG) e).support) (h : Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) ω) : Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O e ω u) :=
  bad_runF (WPW Pb A n M fu Tl Sim κ mU mν mG) O [e] ω h _ (evg_supp Pb O A n M fu Tl Sim κ mU mν mG e he ω u hu)
theorem lv_early (c j : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (H : HypF0 a Pb b c j) (hxe : xe j = true) (hsrc : (bt b.KL (c / b.P0) j) ∈ Pb.srcs c)
    (hext : extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)])
    (fC : ℕ → ℕ) (hM : M (bt b.KL (c / b.P0) j) = a.Mc c j) (hfu : fu (bt b.KL (c / b.P0) j) = fC j)
    (hcost : ∃ Cb Ce : ℝ, HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j)) (fu (bt b.KL (c / b.P0) j)) Cb (a.cC j) Ce (a.cSp j))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) (hG : GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue ω x)
    (u : Fin (fu (bt b.KL (c / b.P0) j)) → Tape.Coin (M (bt b.KL (c / b.P0) j))) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) (ue (bt b.KL (c / b.P0) j))) ∨
      Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (restL b.P0 b.KL WOL.glue b.T c (j + 1))
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) (ue (bt b.KL (c / b.P0) j))) ∨
      GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c (j + 1) xe ue
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) (ue (bt b.KL (c / b.P0) j)))
        (cstep a.NP a.hNP (fun k => b.L.getD k [])
          (([PIns.up (detU (skipD a))] ++
            [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x) := by
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have hX1 : 0 < (bt b.KL (c / b.P0) j) := (fullR_bt _ _ _ hfR).1
  have hXE := not_EL_self a Pb b c j xe H
  obtain ⟨xs, hGL, hRec, hW⟩ := hG
  have hu3 : ue (bt b.KL (c / b.P0) j) ∈ (evν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.ext (bt b.KL (c / b.P0) j))).support := PMF.mem_support_uniformOfFintype _
  have htok : (Ev.ext (bt b.KL (c / b.P0) j) : Ev (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab).tok 0 := hX1
  obtain ⟨l₁, l₂, hsplit, hnbe⟩ := sched_fact (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) WOL.glue b.T H.hP H.hK H.hcT hfR
  have hext' : extIf (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)] := hext
  rw [hext', List.singleton_append] at hsplit
  have hD : ∀ ω2, Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (l₁ ++ Ev.ext (bt b.KL (c / b.P0) j) :: l₂) ω2 →
      Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (restL b.P0 b.KL WOL.glue b.T c (j + 1)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) ω2 (ue (bt b.KL (c / b.P0) j))) := by
    intro ω2 h; rw [← hsplit] at h
    exact doom_evg Pb O A n M fu Tl Sim κ mU mν mG (Ev.ext (bt b.KL (c / b.P0) j)) htok _ ω2 (ue (bt b.KL (c / b.P0) j)) hu3 h
  have hlk := lk_relX a Pb b O A n M fu Tl Sim κ mU mν mG c j (bt b.KL (c / b.P0) j) H rfl fC hM hfu
    (rst (EL a b c j xe) xs ω) x hGL u
  have elk := rst_lk Pb O A n M fu Tl Sim κ mU mν mG (EL a b c j xe) xs hX1 hXE ω u
  erw [elk] at hlk
  rcases hlk with h | h | h | ⟨hG2, hSj, hfr⟩
  · left; exact bad_evg Pb O A n M fu Tl Sim κ mU mν mG (Ev.ext (bt b.KL (c / b.P0) j)) htok _ (ue (bt b.KL (c / b.P0) j)) hu3 h
  · right; left
    exact hD _ (doom_badX (WPW Pb A n M fu Tl Sim κ mU mν mG) O hX1 l₁ l₂ hnbe _ (badXI_rst Pb A n M fu Tl Sim κ mU mν mG hXE h))
  · right; left
    obtain ⟨Cb, Ce, hc⟩ := hcost
    exact hD _ (WReach.doom_cost (WPW Pb A n M fu Tl Sim κ mU mν mG) O (bt b.KL (c / b.P0) j) (a.cC j : ℝ) (a.cSp j) hX1 hc l₁ l₂ hnbe _
      (overXI_rst Pb O A n M fu Tl Sim κ mU mν mG hXE h))
  have hE := ext_early a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue H hxe hsrc
    (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) _ xs hG2 hSj ?_ ?_
  · rcases hE with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · intro j' hj' hf' hxe'
    obtain ⟨hE', hS'⟩ := hRec j' hj' hf' hxe'
    have hne := bt_ne a Pb b c j j' H hf' (by omega)
    refine ⟨extD_lk Pb O A n M fu Tl Sim κ mU mν mG hX1 hne u hE', fun rh mh t ds bh hx' => ?_⟩
    obtain ⟨rh0, mh0, t0, ds0, bh0, hx0, -⟩ := hGL
    exact hfr rh0 mh0 t0 ds0 bh0 hx0 j' (by have := H.hj; omega) hf' (by omega)
      (hS' rh0 mh0 t0 ds0 bh0 hx0) rh mh t ds bh hx'
  · obtain ⟨e1, e2⟩ := lk_wt_lg Pb O A n M fu Tl Sim κ mU mν mG hX1 ω u
    rw [e1, hW, WE_lg a Pb b c j xe xs e2]
theorem EL_succ_eq (c j : ℕ) (xe : ℕ → Bool) (h : ¬ (a.full c j = true ∧ xe j = true)) :
    EL a b c (j + 1) xe = EL a b c j xe := by
  funext i
  apply propext
  rw [EL_succ]
  constructor
  · rintro (h' | ⟨h1, h2, -⟩)
    · exact h'
    · exact absurd ⟨h1, h2⟩ h
  · exact Or.inl
theorem WE_succ_eq (c j : ℕ) (xe : ℕ → Bool) (xs : ℕ → WSys.XSt w 990 m₁ m₂) (r : WOL.WR w)
    (h : (a.full c j && xe j) = false) : WE a Pb b c (j + 1) xe xs r = WE a Pb b c j xe xs r := by
  unfold WE
  rw [List.range_succ, List.filter_append, List.filter_singleton, h, cond_false, List.append_nil]
theorem lv_noext (c j : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (H : HypF0 a Pb b c j) (hxe : xe j = false)
    (hext : extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [])
    (fC : ℕ → ℕ) (hM : M (bt b.KL (c / b.P0) j) = a.Mc c j) (hfu : fu (bt b.KL (c / b.P0) j) = fC j)
    (hcost : ∃ Cb Ce : ℝ, HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j)) (fu (bt b.KL (c / b.P0) j)) Cb (a.cC j) Ce (a.cSp j))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) (hG : GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue ω x)
    (u : Fin (fu (bt b.KL (c / b.P0) j)) → Tape.Coin (M (bt b.KL (c / b.P0) j))) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) ∨
      Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (restL b.P0 b.KL WOL.glue b.T c (j + 1)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) ∨
      GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c (j + 1) xe ue (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u)
        (cstep a.NP a.hNP (fun k => b.L.getD k [])
          (([PIns.up (detU (skipD a))] ++
            [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x) := by
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have hX1 : 0 < (bt b.KL (c / b.P0) j) := (fullR_bt _ _ _ hfR).1
  have hXE := not_EL_self a Pb b c j xe H
  obtain ⟨xs, hGL, hRec, hW⟩ := hG
  obtain ⟨l₁, l₂, hsplit, hnbe⟩ := sched_fact (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) WOL.glue b.T H.hP H.hK H.hcT hfR
  have hext' : extIf (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [] := hext
  rw [hext', List.nil_append] at hsplit
  have hlk := lk_relX a Pb b O A n M fu Tl Sim κ mU mν mG c j (bt b.KL (c / b.P0) j) H rfl fC hM hfu
    (rst (EL a b c j xe) xs ω) x hGL u
  have elk := rst_lk Pb O A n M fu Tl Sim κ mU mν mG (EL a b c j xe) xs hX1 hXE ω u
  erw [elk] at hlk
  rcases hlk with h | h | h | ⟨hG2, hSj, hfr⟩
  · exact Or.inl h
  · right; left
    rw [hsplit]
    exact doom_badX (WPW Pb A n M fu Tl Sim κ mU mν mG) O hX1 l₁ l₂ hnbe _ (badXI_rst Pb A n M fu Tl Sim κ mU mν mG hXE h)
  · right; left
    obtain ⟨Cb, Ce, hc⟩ := hcost
    rw [hsplit]
    exact WReach.doom_cost (WPW Pb A n M fu Tl Sim κ mU mν mG) O (bt b.KL (c / b.P0) j) (a.cC j : ℝ) (a.cSp j) hX1 hc l₁ l₂ hnbe _
      (overXI_rst Pb O A n M fu Tl Sim κ mU mν mG hXE h)
  right; right
  have hEq := EL_succ_eq a b c j xe (fun h => by rw [hxe] at h; exact Bool.false_ne_true h.2)
  refine ⟨xs, by rw [hEq]; exact hG2, fun j' hj' hf' hxe' => ?_, ?_⟩
  · have hjj : j' ≠ j := fun e => by rw [e, hxe] at hxe'; exact Bool.false_ne_true hxe'
    have hj'' : j' < j := by omega
    obtain ⟨hE', hS'⟩ := hRec j' hj'' hf' hxe'
    have hne := bt_ne a Pb b c j j' H hf' hjj
    refine ⟨extD_lk Pb O A n M fu Tl Sim κ mU mν mG hX1 hne u hE', fun rh mh t ds bh hx' => ?_⟩
    obtain ⟨rh0, mh0, t0, ds0, bh0, hx0, -⟩ := hGL
    rw [hEq]
    exact hfr rh0 mh0 t0 ds0 bh0 hx0 j' (by have := H.hj; omega) hf' hjj
      (hS' rh0 mh0 t0 ds0 bh0 hx0) rh mh t ds bh hx'
  · obtain ⟨e1, e2⟩ := lk_wt_lg Pb O A n M fu Tl Sim κ mU mν mG hX1 ω u
    rw [e1, hW]
    exact (WE_lg a Pb b c j xe xs e2).symm.trans
      (WE_succ_eq a Pb b c j xe xs _ (by rw [hxe, Bool.and_false])).symm
theorem extD_ext {X X' : ℕ} (hne : X' ≠ X) {xs : ℕ → WSys.XSt w 990 m₁ m₂}
    {ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)} {ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St} (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.ext X))
    (h : ExtD Pb O A n M fu Tl Sim κ mU mν mG X' xs ue ω) :
    ExtD Pb O A n M fu Tl Sim κ mU mν mG X' xs ue (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) ω u) := by
  refine extD_congr Pb O A n M fu Tl Sim κ mU mν mG h ?_ ?_ ?_ ?_ <;>
  · simp only [evg]
    split
    · split
      · rfl
      · first
          | rfl
          | (simp only [finW, Function.update_of_ne hne]; done)
          | simp [finW, WPW, WOL.absorb, Function.update_of_ne hne]
    · rfl
theorem rst_ext (E : ℕ → Prop) (xs : ℕ → WSys.XSt w 990 m₁ m₂) {X : ℕ} (hX : ¬ E X) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (hn : X ∉ Pb.srcs ω.r.c) (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.ext X)) :
    evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) (rst E xs ω) u = rst E xs (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) ω u) := by
  have hs : (rst E xs ω).sl X = ω.sl X := rst_sl_of E xs ω hX
  simp only [evg, hs]
  rcases h : ω.sl X with _ | y | _
  · rfl
  · simp only
    split
    · rfl
    · simp only [finW, rst]
      congr 1
      · simp [WPW, WOL.absorb, hn]
      · funext i
        by_cases hi : i = X
        · subst hi; simp only [Function.update_self, if_neg hX]
        · simp only [Function.update_of_ne hi]
  · rfl
theorem ext_sl_gl {X i : ℕ} (hi : i ≠ X) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.ext X)) :
    (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) ω u).sl i = ω.sl i ∧ (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) ω u).gl i = ω.gl i := by
  simp only [evg]
  split
  · split
    · exact ⟨rfl, rfl⟩
    · simp only [finW, Function.update_of_ne hi]; exact ⟨trivial, trivial⟩
  · exact ⟨rfl, rfl⟩
theorem ext_wt_lg {X : ℕ} (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (hn : X ∉ Pb.srcs ω.r.c) (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.ext X)) :
    (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) ω u).r.wt = ω.r.wt ∧ (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) ω u).r.lg = ω.r.lg := by
  simp only [evg]
  split
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨WOL.absorb_wt_nsrc (P := Pb) _ _ _ hn, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem slotG_ext (c j' : ℕ) {X : ℕ} (hne : bt b.KL (c / b.P0) j' ≠ X) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (mh : Mem w)
    (u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.ext X)) (h : SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' ω mh) :
    SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext X) ω u) mh := by
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨e1, e2⟩ := ext_sl_gl Pb O A n M fu Tl Sim κ mU mν mG hne ω u
  exact ⟨y, by rw [e1]; exact h1, h2, h3, h4, by rw [e2]; exact h5⟩
theorem lv_hor (c j : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (H : HypF0 a Pb b c j) (hxe : xe j = false) (hT : c + 1 = b.T) (hn : (bt b.KL (c / b.P0) j) ∉ Pb.srcs c)
    (hext : extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)])
    (fC : ℕ → ℕ) (hM : M (bt b.KL (c / b.P0) j) = a.Mc c j) (hfu : fu (bt b.KL (c / b.P0) j) = fC j)
    (hcost : ∃ Cb Ce : ℝ, HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j)) (fu (bt b.KL (c / b.P0) j)) Cb (a.cC j) Ce (a.cSp j))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) (hG : GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue ω x)
    (u : Fin (fu (bt b.KL (c / b.P0) j)) → Tape.Coin (M (bt b.KL (c / b.P0) j))) (u3 : Fin (fu (bt b.KL (c / b.P0) j)) → Tape.Coin (M (bt b.KL (c / b.P0) j))) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) u3) ∨
      Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (restL b.P0 b.KL WOL.glue b.T c (j + 1))
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) u3) ∨
      GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c (j + 1) xe ue
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u) u3)
        (cstep a.NP a.hNP (fun k => b.L.getD k [])
          (([PIns.up (detU (skipD a))] ++
            [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU (tc hM hfu u))]).map liftH) x) := by
  have hfR : fullR b.KL (c / b.P0) j = true := by rw [← H.full]; exact H.hf
  have hX1 : 0 < (bt b.KL (c / b.P0) j) := (fullR_bt _ _ _ hfR).1
  have hXE := not_EL_self a Pb b c j xe H
  obtain ⟨xs, hGL, hRec, hW⟩ := hG
  have hu3 : u3 ∈ (evν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.ext (bt b.KL (c / b.P0) j))).support := PMF.mem_support_uniformOfFintype _
  have htok : (Ev.ext (bt b.KL (c / b.P0) j) : Ev (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab).tok 0 := hX1
  obtain ⟨l₁, l₂, hsplit, hnbe⟩ := sched_fact (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) WOL.glue b.T H.hP H.hK H.hcT hfR
  have hext' : extIf (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)] := hext
  rw [hext', List.singleton_append] at hsplit
  have hD : ∀ ω2, Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (l₁ ++ Ev.ext (bt b.KL (c / b.P0) j) :: l₂) ω2 →
      Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (restL b.P0 b.KL WOL.glue b.T c (j + 1)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) ω2 u3) := by
    intro ω2 h; rw [← hsplit] at h
    exact doom_evg Pb O A n M fu Tl Sim κ mU mν mG (Ev.ext (bt b.KL (c / b.P0) j)) htok _ ω2 u3 hu3 h
  have hlk := lk_relX a Pb b O A n M fu Tl Sim κ mU mν mG c j (bt b.KL (c / b.P0) j) H rfl fC hM hfu
    (rst (EL a b c j xe) xs ω) x hGL u
  have elk := rst_lk Pb O A n M fu Tl Sim κ mU mν mG (EL a b c j xe) xs hX1 hXE ω u
  erw [elk] at hlk
  rcases hlk with h | h | h | ⟨hG2, hSj, hfr⟩
  · left; exact bad_evg Pb O A n M fu Tl Sim κ mU mν mG (Ev.ext (bt b.KL (c / b.P0) j)) htok _ u3 hu3 h
  · right; left
    exact hD _ (doom_badX (WPW Pb A n M fu Tl Sim κ mU mν mG) O hX1 l₁ l₂ hnbe _ (badXI_rst Pb A n M fu Tl Sim κ mU mν mG hXE h))
  · right; left
    obtain ⟨Cb, Ce, hc⟩ := hcost
    exact hD _ (WReach.doom_cost (WPW Pb A n M fu Tl Sim κ mU mν mG) O (bt b.KL (c / b.P0) j) (a.cC j : ℝ) (a.cSp j) hX1 hc l₁ l₂ hnbe _
      (overXI_rst Pb O A n M fu Tl Sim κ mU mν mG hXE h))
  set ω2 := evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω u with hω2
  obtain ⟨e1, e2⟩ := lk_wt_lg Pb O A n M fu Tl Sim κ mU mν mG hX1 ω u
  have hc2 : ω2.r.c = c := by
    obtain ⟨-, -, -, -, -, -, -, hcc, -⟩ := hG2
    exact hcc
  have hn2 : (bt b.KL (c / b.P0) j) ∉ Pb.srcs ω2.r.c := by rw [hc2]; exact hn
  have ext := ext_suppX a Pb b O A n M fu Tl Sim κ mU mν mG c j H hn hT _ _ hG2 _
    (evg_supp Pb O A n M fu Tl Sim κ mU mν mG (Ev.ext (bt b.KL (c / b.P0) j)) htok _ u3 hu3)
  have eex := rst_ext Pb O A n M fu Tl Sim κ mU mν mG (EL a b c j xe) xs hXE ω2 hn2 u3
  erw [eex] at ext
  rcases ext with h | h
  · exact Or.inl h
  right; right
  have hEq := EL_succ_eq a b c j xe (fun h => by rw [hxe] at h; exact Bool.false_ne_true h.2)
  refine ⟨xs, by rw [hEq]; exact h, fun j' hj' hf' hxe' => ?_, ?_⟩
  · have hjj : j' ≠ j := fun e => by rw [e, hxe] at hxe'; exact Bool.false_ne_true hxe'
    have hj'' : j' < j := by omega
    obtain ⟨hE', hS'⟩ := hRec j' hj'' hf' hxe'
    have hne := bt_ne a Pb b c j j' H hf' hjj
    refine ⟨extD_ext Pb O A n M fu Tl Sim κ mU mν mG hne u3
      (extD_lk Pb O A n M fu Tl Sim κ mU mν mG hX1 hne u hE'), fun rh mh t ds bh hx' => ?_⟩
    obtain ⟨rh0, mh0, t0, ds0, bh0, hx0, -⟩ := hGL
    rw [hEq, ← eex]
    have hS2 := hfr rh0 mh0 t0 ds0 bh0 hx0 j' (by have := H.hj; omega) hf' hjj
      (hS' rh0 mh0 t0 ds0 bh0 hx0) rh mh t ds bh hx'
    exact slotG_ext a Pb b O A n M fu Tl Sim κ mU mν mG c j' hne _ mh u3 hS2
  · obtain ⟨f1, f2⟩ := ext_wt_lg Pb O A n M fu Tl Sim κ mU mν mG ω2 hn2 u3
    rw [f1, e1, hW]
    exact (WE_lg a Pb b c j xe xs (f2.trans e2)).symm.trans
      (WE_succ_eq a Pb b c j xe xs _ (by rw [hxe, Bool.and_false])).symm
def x0 : WSys.XSt w 990 m₁ m₂ := ⟨[], fun _ => none, fun _ => none, fun _ => Word.zero w, fun _ => Word.zero w, []⟩
theorem rst_triv (E : ℕ → Prop) (hE : ∀ i, ¬ E i) (xs : ℕ → WSys.XSt w 990 m₁ m₂)
    (ω : WS w 990 m₁ m₂ (WOL.WR w)) (hw : ω.r.wt = []) : rst E xs ω = ω := by
  obtain ⟨⟨h, c, L, ip, V, rq, fnd, an, tr, wt, pend, lg⟩, sl, gl, inp, out, flag, dead⟩ := ω
  simp only at hw
  subst hw
  simp only [rst, hE, if_false]
theorem goodLR_zero (c : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (x : CSt w a.NP) (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c 0 ω x) :
    GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c 0 xe ue ω x := by
  have hw : ω.r.wt = [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl⟩ := hG
    exact hl.2.1
  have hE : ∀ i, ¬ EL a b c 0 xe i := fun i ⟨j', hj', _⟩ => by omega
  refine ⟨fun _ => x0, ?_, fun j' hj' => by omega, ?_⟩
  · rw [rst_triv _ hE _ ω hw]; exact hG
  · rw [hw]; rfl
theorem skip_mem (x : CSt w a.NP) (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w)
    (hx : x.1.2 = (some (rh, mh, t), ds, bh)) :
    (cstep a.NP a.hNP (fun k => b.L.getD k []) ([PIns.up (detU (skipD a))].map liftH) x).1.2 =
      (some (lvU a rh, mh, t ++ []), ds, bh) := by
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx
  subst hx
  rw [List.map_cons, List.map_nil]
  simp only [liftH]
  rw [cstep_up]
  simp only [cstep, ievl, cntQ, detU, skipD, Option.map, Nat.add_zero]
theorem lv_emp (c j : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (hj : j < a.L) (hf : a.full c j = false) (hL8 : 8 * a.L ≤ 2 ^ w)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) (hG : GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue ω x) :
    GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c (j + 1) xe ue ω
      (cstep a.NP a.hNP (fun k => b.L.getD k []) ([PIns.up (detU (skipD a))].map liftH) x) := by
  obtain ⟨xs, hGL, hRec, hW⟩ := hG
  have hEq := EL_succ_eq a b c j xe (fun h => by rw [hf] at h; exact Bool.false_ne_true h.1)
  refine ⟨xs, ?_, fun j' hj' hf' hxe' => ?_, ?_⟩
  · rw [hEq]; exact goodE a Pb b O A n M fu Tl Sim κ mU mν mG c j hj hf hL8 _ x hGL
  · have hjj : j' ≠ j := fun e => by rw [e, hf] at hf'; exact Bool.false_ne_true hf'
    obtain ⟨hE', hS'⟩ := hRec j' (by omega) hf' hxe'
    refine ⟨hE', fun rh mh t ds bh hx' => ?_⟩
    obtain ⟨rh0, mh0, t0, ds0, bh0, hx0, -⟩ := hGL
    rw [skip_mem a b x rh0 mh0 t0 ds0 bh0 hx0] at hx'
    simp only [Prod.mk.injEq, Option.some.injEq] at hx'
    rw [hEq, ← hx'.1.2.1]
    exact hS' rh0 mh0 t0 ds0 bh0 hx0
  · rw [hW]
    exact (WE_succ_eq a Pb b c j xe xs _ (by rw [hf, Bool.false_and])).symm
end rel
section gbdue
open OblivHT OblivHT2 Headline.WAccF Headline.WPre Headline.WIdealD Headline.Ghost Headline.GKey Headline.XLoop Headline.PCorr Headline.Seg Headline.DispC
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
noncomputable def postBR (c : ℕ) : List (PIns (CS w) w) :=
  [PIns.up (detU fun r m => (lvU a r, m, []))] ++
    ([PIns.up (detU fun r m => (riU (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))] ++
      (dopProg a.baseP a.SpP (a.pI c) (a.CP c) ++
        ([PIns.up (detU fun r m => (finU r, m, []))] ++ [PIns.up (detU fun r m => (dueU a r, m, []))])))
theorem ievl_postBR (c : ℕ) (S : ℕ → Trace) (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w)
    (bh : Hist w) (D : Fin a.NP → Word w) (mL : Mem w) (i : ℕ) (hD : ∀ j : Fin a.NP, D j = mL j)
    (hA : AddrRun a.NP (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL)
    (hg : gok a.SpP (a.CP c) (gcnt (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990)))
      (seg S (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL i) = true) :
    (ievl a.NP a.hNP (postBR a c) (some (rh, mh, t), ds, bh) D S i).1 =
      (some (dueU a (finU (dctl (a.pI c) (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))
            (seg S (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL i))), mh,
          t ++ (ldTr a.sbP 990 ++
            relT a.baseP (trs (seg S (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL i)))),
        (lexec (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL).1,
        seg S (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL i) ∧
    (∀ j : Fin a.NP, (ievl a.NP a.hNP (postBR a c) (some (rh, mh, t), ds, bh) D S i).2.1 j =
      (lexec (a.pI c) (getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990))) mL).2.1 j) ∧
    cntQ (postBR a c) = Dict.cnt (a.pI c) := by
  have hs : startU ((some (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990), mh, t ++ [] ++ ldTr a.sbP 990), ds, bh) : CS w) =
      (some (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990), mh, t ++ [] ++ ldTr a.sbP 990),
        getDS (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990)), []) := rfl
  have e := ievl_dopProg a.NP a.hNP a.baseP a.SpP S (a.pI c) (a.CP c)
    (some (riU (setLx (ldW a.sbP (lvU a rh) mh 990) 990), mh, t ++ [] ++ ldTr a.sbP 990), ds, bh) D mL i hD
    (by rw [hs]; exact hA)
  rw [hs] at e
  simp only at e
  simp only [postBR, List.singleton_append, ievl_up, detU_some]
  rw [ievl_append_full]
  rw [e.1]
  rw [finD_ok a.baseP a.SpP _ _ _ _ _ _ _ hg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ievl, detU_some, List.append_nil, List.append_assoc]
  · intro j
    simp only [ievl]
    exact e.2.1 j
  · simp only [cntQ, cntQ_append, cntQ_dopProg, Nat.add_zero]
theorem stB_due (c : ℕ) (hd : Pb.due (c + 1) = true) (r : WOL.WR w) :
    WOL.stB Pb c r = { r with
      V := WOL.neW r :: r.V, ip := r.ip + Pb.nI c, c := c + 1,
      tr := r.tr ++ ldTr Pb.sbP 990 ++ relT Pb.baseP (WOL.simSeg r.L r.ip (Pb.nI c)) } := by
  simp only [WOL.stB, hd]; rfl
theorem goodC_due (c : ℕ) (H : HypCR a Pb b c) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodL a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c a.L ω x) :
    GoodRc a Pb b O A n M fu Tl Sim κ mU mν mG c { ω with r := WOL.stB Pb c ω.r }
      (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR a c).map liftH) x) ∧
    ∀ rh0 mh0 t0 ds0 bh0, x.1.2 = (some (rh0, mh0, t0), ds0, bh0) →
      ∀ rh' mh' t' ds' bh', (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR a c).map liftH) x).1.2 =
        (some (rh', mh', t'), ds', bh') → mh' = mh0 := by
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hI3, hi, hipF, hLL, hpg, ht, hfd, han, hop, had, hda, hD, hS, hlg, hwt,
    hVL⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hD
  subst hx
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, -⟩ := hD
  have hw := H.ah.hw
  have hw1 : 1 ≤ w := one_le_w hw
  set S : ℕ → Trace := fun k => b.L.getD k [] with hSdef
  have hlvU : lvU a rh = setLx (setPh rh 7) 0 := by
    simp only [lvU]; rw [if_neg (by rw [hI3.2.2.1]; omega)]
  set rld := setLx (ldW a.sbP (lvU a rh) mh 990) 990 with hrld
  have hokL : Ok c rld := by
    rw [hrld, hlvU]
    exact ok_of_disp (disp_trans (disp_setLx _ 990) (disp_ldW _ _ _ le_rfl))
      (ok_of_disp (disp_setLx _ 0) (ok_setPh _ _ hI3.2.2.2))
  have hKL : KD rh rld := kd_trans (kd_trans (kd_lvU a rh) (kd_ldW _ _ _)) (kd_setLx _ _)
  obtain ⟨hR8, hpcR, -⟩ := riU_props hw c rld hokL
  set rR := riU rld with hrR
  have hgsR : getDS rR = { getDS rld with ne := neOf rld } := riU_ne hw1 rld
  have hAR : AddrRun a.NP (a.pI c) (getDS rR) mL := by
    rw [H.pI]
    exact addrRun_of (insertP_addr _ _) (le_trans H.bB (le_trans (Nat.le_add_right _ _) H.NPb)) _ mL
  set sg := seg S (a.pI c) (getDS rR) mL i with hsg
  have hgR : gcnt rR = pgcnt rh := by rw [hrR, gcnt_riU, hrld, pgcnt_ld, pgcnt_lvU]
  have hgk : gok a.SpP (a.CP c) (gcnt rR) sg = true := by
    rw [gok_eq_gokT, hsg, seg_traces]
    refine gokT_mono _ _ _ (gcnt rR) (sumLen b.L i) (by rw [hgR]; exact hpg) ?_
    rw [hi, hipF]; exact H.gk
  obtain ⟨e1, e2, e3⟩ := ievl_postBR a c S rh mh t ds bh D mL i hDm hAR hgk
  have ecs : cstep a.NP a.hNP S ((postBR a c).map liftH) ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0, (ievl a.NP a.hNP (postBR a c) (some (rh, mh, t), ds, bh) D S i).1),
        (ievl a.NP a.hNP (postBR a c) (some (rh, mh, t), ds, bh) D S i).2.1, i + Dict.cnt (a.pI c)) := by
    simp only [cstep, ievl_liftH, cntQ_liftH, e3]
  rw [ecs, e1]
  set r3 := dctl (a.pI c) rR sg with hr3
  have hst3 : Stab r3 rR := (dctl_props (a.pI c) rR sg (by rw [hpcR]; simpa using H.ah.hlI)).1
  have hok3 : Ok c r3 := ok_of_disp (disp_of_stab hst3) hR8.2
  have hP9 := finU_props hw c H.ah.hc r3 hok3
  have hdu : dueU a (finU r3) = setPh (finU r3) 10 := by
    simp only [dueU]; rw [hP9.2.2, H.due]; rfl
  have hstB := stB_due Pb c H.Pdue ω.r
  have hdan : dueU a (finU r3) anR = r3 anR := by
    unfold dueU
    split_ifs <;> simp (config := {decide := true}) only [finU, setPh, setCtr, Function.update_apply, if_false]
  have han0 : dueU a (finU r3) anR = ω.r.an := by
    rw [hdan, hst3 anR (by decide) (by decide) (by decide) (by decide) (by decide), hrR, riU_an,
      (kd_lvOf hKL).2.2.1]
    exact han
  have hgdu : gcnt (dueU a (finU r3)) = gcnt r3 := by
    have f1 : gcnt (dueU a (finU r3)) = gcnt (finU r3) := by
      unfold dueU; split_ifs <;> simp (config := {decide := true}) only [gcnt, setPh, Function.update_apply, if_false]
    have f2 : gcnt (finU r3) = gcnt r3 := by
      simp (config := {decide := true}) only [gcnt, finU, setPh, setCtr, Function.update_apply, if_false]
    rw [f1, f2]
  have hlk := insert_spec b.lv (b.cDf c) b.bB (b.nEf c) (getDS rR) mL H.cD H.bB hRep.1
  have hRep' := rep_insert b.lv (b.cDf c) b.bB (b.nEf c) (getDS rR) mL _ H.cD H.bB hRep
  rw [← H.pI] at hlk hRep'
  have hne : (getDS rR).ne = WOL.neW ω.r := by
    rw [hgsR]
    obtain ⟨k1, -, k3, -, -, -⟩ := kd_lvOf hKL
    have k4 : rld opR = rh opR := hKL opR (by unfold HD; decide)
    have k5 : rld daR = rh daR := hKL daR (by unfold HD; decide)
    simp only [neOf, WOL.neW, k1, k3, k4, k5, hop, had, hda, han]
  refine ⟨?_, fun rh0 mh0 t0 ds0 bh0 h0 rh' mh' t' ds' bh' h' => ?_⟩
  swap
  · simp only [Prod.mk.injEq, Option.some.injEq] at h0 h'
    rw [← h'.1.2.1, h0.1.2.1]
  refine ⟨dueU a (finU r3), mh, t ++ (ldTr a.sbP 990 ++ relT a.baseP (trs sg)), _, _, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show hh0 = (WOL.stB Pb c ω.r).h
    rw [hstB]; exact hh
  · show (WOL.stB Pb c ω.r).c = c + 1
    rw [hstB]
  · rw [hdu]; exact ph_set _ (by omega)
  · rw [hdu]; exact ok_setPh _ _ hP9.2
  · show i + Dict.cnt (a.pI c) = (WOL.stB Pb c ω.r).ip
    rw [hstB, hi, H.nI]
  · show (WOL.stB Pb c ω.r).ip = _
    rw [hstB, hipF, H.nI]
  · show (WOL.stB Pb c ω.r).L = b.L
    rw [hstB]; exact hLL
  · rw [hgdu, sumLen_add]
    refine le_trans (gcnt_dctl_le _ _ _) ?_
    have e : (sg.map fun x => x.2.length).sum =
        (((List.range (Dict.cnt (a.pI c))).map fun k => b.L.getD (i + k) []).map List.length).sum := by
      rw [← seg_traces S (a.pI c) (getDS rR) mL i, List.map_map]; rfl
    rw [e, hgR]; omega
  · show _ = (WOL.stB Pb c ω.r).tr
    rw [hstB, ht, H.sbP, H.baseP, H.nI, hLL, ← hi, hsg, trs_seg, List.append_assoc]; rfl
  · show _ = (WOL.stB Pb c ω.r).an
    rw [hstB]; exact han0
  · refine ⟨(lexec (a.pI c) (getDS rR) mL).2.1, σ, St, fun j => e2 j, ?_, ?_, ?_, ?_, ?_⟩
    · show Rep _ b.lv (b.cDf c + 1) b.bB (b.nEf c)
        ((WOL.stB Pb c ω.r).V ++ arr (lexec (a.pI c) (getDS rR) mL).2.1 b.bB (b.nEf c))
      rw [hstB, hlk.2.2]
      rw [hne] at hRep'
      exact hRep'
    · show ∀ e ∈ (WOL.stB Pb c ω.r).V, tagSt (e 1) = 0
      rw [hstB]
      intro e he
      rcases List.mem_cons.1 he with rfl | he'
      · simp [WOL.neW, tagSt, Word.zero]
      · exact hVf e he'
    · rw [hlk.2.2]; exact hBok
    · exact hSt
    · intro j hj hf
      show MarkInv Pb (bt b.KL (c / b.P0) j) (WOL.stB Pb c ω.r).lg (c / b.P0 * b.P0) (σ j)
      rw [hstB]
      exact hMk j hj hf
  · intro j hj hf hcT
    exact hS j hj hf (Or.inr hcT)
  · intro q hq
    have e : (WOL.stB Pb c ω.r).lg = ω.r.lg := by rw [hstB]
    rw [e] at hq
    rcases hlg q hq with h' | h'
    · omega
    · rw [h']
  · show (WOL.stB Pb c ω.r).wt = []
    rw [hstB]; exact hwt
  · exact vl_of_vlA (r' := WOL.stB Pb c ω.r) hVL (WOL.neW ω.r) (by rw [had]; rfl) (by rw [hstB]) (by rw [hstB])
theorem goodR_of (c : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)) (H : HypCR a Pb b c)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) (hG : GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c a.L xe ue ω x) :
    GoodR a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue { ω with r := WOL.stB Pb c ω.r }
      (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR a c).map liftH) x) := by
  obtain ⟨xs, hGL, hRec, hW⟩ := hG
  have est : rst (EL a b c a.L xe) xs { ω with r := WOL.stB Pb c ω.r } =
      { rst (EL a b c a.L xe) xs ω with r := WOL.stB Pb c (rst (EL a b c a.L xe) xs ω).r } := by
    rw [stB_due Pb c H.Pdue ω.r, stB_due Pb c H.Pdue]
    rfl
  obtain ⟨hC, hmh⟩ := goodC_due a Pb b O A n M fu Tl Sim κ mU mν mG c H _ x hGL
  have hs := stB_due Pb c H.Pdue ω.r
  refine ⟨xs, (congrArg (fun ω' : (WPW Pb A n M fu Tl Sim κ mU mν mG).St => GoodRc a Pb b O A n M fu Tl Sim κ mU mν mG c ω'
    (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR a c).map liftH) x)) est).mpr hC,
    fun j' hj' hf' hxe' => ?_, ?_⟩
  · obtain ⟨hE, hS⟩ := hRec j' hj' hf' hxe'
    refine ⟨extD_congr Pb O A n M fu Tl Sim κ mU mν mG hE rfl rfl rfl (by show (WOL.stB Pb c ω.r).pend _ = _; rw [hs]),
      fun rh mh t ds bh hx' => ?_⟩
    obtain ⟨rh0, mh0, t0, ds0, bh0, hx0, -⟩ := hGL
    rw [hmh rh0 mh0 t0 ds0 bh0 hx0 rh mh t ds bh hx']
    exact (congrArg (fun ω' : (WPW Pb A n M fu Tl Sim κ mU mν mG).St => SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' ω' mh0) est).mpr
      (hS rh0 mh0 t0 ds0 bh0 hx0)
  · show (WOL.stB Pb c ω.r).wt = WE a Pb b c a.L xe xs (WOL.stB Pb c ω.r)
    rw [hs, WE_lg a Pb b c a.L xe xs (r' := { ω.r with
      V := WOL.neW ω.r :: ω.r.V, ip := ω.r.ip + Pb.nI c, c := c + 1,
      tr := ω.r.tr ++ ldTr Pb.sbP 990 ++ relT Pb.baseP (WOL.simSeg ω.r.L ω.r.ip (Pb.nI c)) }) rfl]
    exact hW
end gbdue
section accdata
open Headline.WAccF
variable (a : APar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
variable (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (c : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (hc : c + 1 < 2 ^ w * 2 ^ w) (hCP : a.CP c < 2 ^ w * 2 ^ w)
  (hlL : (a.pL c).length < 2 ^ w) (hlI : (a.pI c).length < 2 ^ w)
  (hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s)
  (hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s)
noncomputable def embS (u : (chainD a O hw fP fC hLw hcC c hlay a.L).V) :
    (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII).V :=
  ((), ((), ((), ((), ((u, ()), ((), ((), ())))))))
theorem accS_sReb_prog (u : (chainD a O hw fP fC hLw hcC c hlay a.L).V) (hdue : a.due (c + 1) = true) :
    (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII).prog
        (embS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII u) ++
      (pfD_sReb a O hw fP (c + 1) hdue).prog () =
      preA a c ++ ((chainD a O hw fP fC hLw hcC c hlay a.L).prog u ++ postBR a c) := by
  have e1 : (pfD_accS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII).prog
        (embS a O hw fP fC hLw hcC c hdis hlay hc hCP hlL hlI hIL hII u) =
      [PIns.up (detU fun r m => (entU r, m, []))] ++
        (dopProg a.baseP a.SpP (a.pL c) (a.CP c) ++
          ([PIns.up (detU fun r m => (lkU r, m, []))] ++
            ([PIns.up (detU fun r m => (spU (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))] ++
              ((pfD_sLoop a O hw fP fC hLw hcC c hlay).prog (u, ()) ++
                ([PIns.up (detU fun r m => (riU (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))] ++
                  (dopProg a.baseP a.SpP (a.pI c) (a.CP c) ++
                    [PIns.up (detU fun r m => (finU r, m, []))])))))) := rfl
  have e2 : (pfD_sLoop a O hw fP fC hLw hcC c hlay).prog (u, ()) =
      (chainD a O hw fP fC hLw hcC c hlay a.L).prog u ++ [PIns.up (detU fun r m => (lvU a r, m, []))] := rfl
  have e3 : (pfD_sReb a O hw fP (c + 1) hdue).prog () = [PIns.up (detU fun r m => (dueU a r, m, []))] := rfl
  rw [e1, e2, e3]
  simp only [preA, postBR, List.append_assoc]
end accdata
end Headline.WRelR3
end
section
set_option autoImplicit false
namespace Headline.WRelR4
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg Headline.Frame CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
section segsplit
variable {K m₁ m₂ : ℕ} (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
def segSp : (l₁ : List (Ev P.Lab)) → {l₂ : List (Ev P.Lab)} → segU P (l₁ ++ l₂) → segU P l₁ × segU P l₂
  | [], _, z => ((), z)
  | _ :: l₁, _, z => ((z.1, (segSp l₁ z.2).1), (segSp l₁ z.2).2)
def segJn : (l₁ : List (Ev P.Lab)) → {l₂ : List (Ev P.Lab)} → segU P l₁ → segU P l₂ → segU P (l₁ ++ l₂)
  | [], _, _, z₂ => z₂
  | _ :: l₁, _, z₁, z₂ => (z₁.1, segJn l₁ z₁.2 z₂)
theorem segSp_jn : ∀ (l₁ : List (Ev P.Lab)) {l₂ : List (Ev P.Lab)} (z₁ : segU P l₁) (z₂ : segU P l₂),
    segSp P l₁ (segJn P l₁ z₁ z₂) = (z₁, z₂)
  | [], _, _, _ => rfl
  | _ :: l₁, _, z₁, z₂ => by
    simp only [segSp, segJn, segSp_jn l₁ z₁.2 z₂]
theorem segg_sp : ∀ (l₁ l₂ : List (Ev P.Lab)) (ω : P.St) (z : segU P (l₁ ++ l₂)),
    segg P k O (l₁ ++ l₂) ω z = segg P k O l₂ (segg P k O l₁ ω (segSp P l₁ z).1) (segSp P l₁ z).2
  | [], _, _, _ => rfl
  | _ :: l₁, l₂, _, z => segg_sp l₁ l₂ _ z.2
theorem segν_sp : ∀ (l₁ l₂ : List (Ev P.Lab)),
    (segν P (l₁ ++ l₂)).map (segSp P l₁) = (segν P l₁).bind fun a => (segν P l₂).map fun b => (a, b)
  | [], l₂ => by
    simp only [segν, PMF.pure_bind]
    rfl
  | e :: l₁, l₂ => by
    have ih := segν_sp l₁ l₂
    show ((evν P e).bind fun u => (segν P (l₁ ++ l₂)).map fun v => (u, v)).map (segSp P (e :: l₁)) = _
    simp only [segν, PMF.map_bind, PMF.bind_bind, PMF.map_comp]
    congr 1; funext u
    have e1 : ((segSp P (e :: l₁) (l₂ := l₂)) ∘ fun v : segU P (l₁ ++ l₂) => (u, v)) =
        (fun q : segU P l₁ × segU P l₂ => ((u, q.1), q.2)) ∘ segSp P l₁ := rfl
    rw [e1, ← PMF.map_comp, ih, PMF.map_bind]
    simp only [PMF.bind_map, PMF.map_comp]
    rfl
def segCast {l l' : List (Ev P.Lab)} (h : l = l') (z : segU P l) : segU P l' := h ▸ z
theorem segg_cast {l l' : List (Ev P.Lab)} (h : l = l') (ω : P.St) (z : segU P l) :
    segg P k O l' ω (segCast P h z) = segg P k O l ω z := by
  subst h; rfl
theorem segν_full : ∀ (l : List (Ev P.Lab)), (∀ e ∈ l, ∀ u, u ∈ (evν P e).support) →
    ∀ z, z ∈ (segν P l).support
  | [], _, z => by simp [segν]
  | e :: l, h, z => by
    show z ∈ ((evν P e).bind fun u => (segν P l).map fun v => (u, v)).support
    rw [PMF.mem_support_bind_iff]
    refine ⟨z.1, h e List.mem_cons_self z.1, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨z.2, segν_full l (fun e' he' => h e' (List.mem_cons_of_mem _ he')) z.2, rfl⟩
theorem segg_supp (l : List (Ev P.Lab)) (hl : ∀ e ∈ l, e.tok 0) (ω : P.St) (z : segU P l)
    (hz : z ∈ (segν P l).support) : segg P 0 O l ω z ∈ (runF P 0 O l ω).support := by
  rw [runF_tape P 0 O l hl ω]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
end segsplit
section lks
variable {Lab : Type} (P0 K : ℕ) (G : Glue Lab) (T : ℕ)
def lksN (c : ℕ) : ℕ → List (Ev Lab)
  | 0 => []
  | n + 1 => lksN c n ++ lvl P0 K G T c n
theorem lksN_eq (c : ℕ) : ∀ n, lksN P0 K G T c n = (List.range n).flatMap (lvl P0 K G T c)
  | 0 => rfl
  | n + 1 => by
    rw [lksN, lksN_eq c n, List.range_succ, List.flatMap_append, List.flatMap_singleton]
theorem lks_eq (c : ℕ) : lks P0 K G T c = lksN P0 K G T c K := (lksN_eq P0 K G T c K).symm
end lks
theorem lvl_full {P0 K T c j : ℕ} (hf : fullR K (c / P0) j = true) :
    lvl (Lab := WOL.WLab) P0 K WOL.glue T c j =
      Ev.env (WOL.WLab.gl c j) :: Ev.lk (bt K (c / P0) j) :: extIf P0 K T c (bt K (c / P0) j) := by
  simp only [lvl, hf, if_true]; rfl
theorem lvl_emp {P0 K T c j : ℕ} (hf : fullR K (c / P0) j = false) :
    lvl (Lab := WOL.WLab) P0 K WOL.glue T c j = [Ev.env (WOL.WLab.gl c j)] := by
  simp only [lvl, hf, Bool.false_eq_true, if_false, List.append_nil]; rfl
theorem heq_cast_app {V V' β : Type} (e : V = V') {f : V → β} {f' : V' → β} (h : HEq f f') (v' : V') :
    f (cast e.symm v') = f' v' := by
  subst e; cases h; rfl
section chain
open Classical OblivHT OblivHT2 Headline.WAccF Headline.WRelR3
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
noncomputable def zlk {c j : ℕ} (hf : fullR b.KL (c / b.P0) j = true)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    Fin (fu (bt b.KL (c / b.P0) j)) → Tape.Coin (M (bt b.KL (c / b.P0) j)) :=
  (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full hf) z).2.1
noncomputable def zex {c j : ℕ} (hf : fullR b.KL (c / b.P0) j = true)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j)) :=
  (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full hf) z).2.2
theorem segg_lvl_full {c j : ℕ} (hf : fullR b.KL (c / b.P0) j = true) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j) ω z =
      segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j))
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.lk (bt b.KL (c / b.P0) j)) ω
          (zlk Pb b A n M fu Tl Sim κ mU mν mG hf z)) (zex Pb b A n M fu Tl Sim κ mU mν mG hf z) := by
  rw [← segg_cast (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl_full hf)]
  rfl
theorem segg_lvl_emp {c j : ℕ} (hf : fullR b.KL (c / b.P0) j = false) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j) ω z = ω := by
  rw [← segg_cast (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl_emp hf)]
  rfl
theorem lvl_supp (c j : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j) ω z ∈
      (runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j) ω).support := by
  have hev : ∀ e ∈ lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j,
      (∃ l, e = Ev.env l) ∨ (∃ i, 0 < i ∧ (e = Ev.lk i ∨ e = Ev.ext i)) := by
    intro e he
    simp only [lvl, List.mem_append] at he
    rcases he with he | he
    · simp only [envs, WOL.glue, List.map_cons, List.map_nil, List.mem_singleton] at he
      exact Or.inl ⟨_, he⟩
    · split at he
      · rename_i hf
        have h0 := (fullR_bt b.KL _ _ hf).1
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact Or.inr ⟨_, h0, Or.inl rfl⟩
        · unfold extIf at he
          split at he
          · simp only [List.mem_singleton] at he; exact Or.inr ⟨_, h0, Or.inr he⟩
          · simp at he
      · simp at he
  refine segg_supp (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ (fun e he => ?_) ω z
    (segν_full (WPW Pb A n M fu Tl Sim κ mU mν mG) _ (fun e he u => ?_) z)
  · rcases hev e he with ⟨l, rfl⟩ | ⟨i, hi, rfl | rfl⟩
    · trivial
    · trivial
    · exact hi
  · rcases hev e he with ⟨l, rfl⟩ | ⟨i, hi, rfl | rfl⟩
    · show u ∈ (PMF.pure ()).support
      rw [PMF.support_pure]
      exact Set.mem_singleton_iff.mpr (Subsingleton.elim (α := Unit) _ _)
    · exact PMF.mem_support_uniformOfFintype _
    · exact PMF.mem_support_uniformOfFintype _
variable (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) (c : ℕ)
  (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
  (hM : ∀ j < a.L, a.full c j = true → M (bt b.KL (c / b.P0) j) = a.Mc c j)
  (hfu : ∀ j < a.L, a.full c j = true → fu (bt b.KL (c / b.P0) j) = fC j)
noncomputable def cvL (j : ℕ) (hj : j < a.L)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    (pfD_sLev a O hw fP fC hLw hcC c hlay j).V :=
  if hf : a.full c j = true then
    cast (sLev_full a O hw fP fC hLw hcC hlay c j hj hf).1.symm
      ((), tc (hM j hj hf) (hfu j hj hf) (zlk Pb b A n M fu Tl Sim κ mU mν mG (hfR j hj hf) z))
  else cast (sLev_emp a O hw fP fC hLw hcC hlay c j hj hf).1.symm ()
theorem cvL_full (j : ℕ) (hj : j < a.L) (hf : a.full c j = true)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    (pfD_sLev a O hw fP fC hLw hcC c hlay j).prog
        (cvL a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj z) =
      [PIns.up (detU (skipD a))] ++
        [PIns.up (ccU O (cLev a c j) (a.csb j) (fC j) ldU svU
          (tc (hM j hj hf) (hfu j hj hf) (zlk Pb b A n M fu Tl Sim κ mU mν mG (hfR j hj hf) z)))] := by
  rw [cvL, dif_pos hf]
  exact heq_cast_app (sLev_full a O hw fP fC hLw hcC hlay c j hj hf).1 (sLev_full a O hw fP fC hLw hcC hlay c j hj hf).2.2 _
theorem cvL_emp (j : ℕ) (hj : j < a.L) (hf : ¬ a.full c j = true)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    (pfD_sLev a O hw fP fC hLw hcC c hlay j).prog
        (cvL a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj z) =
      [PIns.up (detU (skipD a))] := by
  rw [cvL, dif_neg hf]
  exact heq_cast_app (sLev_emp a O hw fP fC hLw hcC hlay c j hj hf).1 (sLev_emp a O hw fP fC hLw hcC hlay c j hj hf).2.2 _
noncomputable def cvN : (k : ℕ) → k ≤ a.L →
    segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) →
    (chainD a O hw fP fC hLw hcC c hlay k).V
  | 0, _, _ => ()
  | k + 1, hk, z =>
    (cvN k (by omega) (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG)
        (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).1,
      cvL a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k (by omega)
        (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).2)
def ExtL (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)) (j : ℕ)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) : Prop :=
  ∀ hf : fullR b.KL (c / b.P0) j = true, xe j = true → ∀ ω' : (WPW Pb A n M fu Tl Sim κ mU mν mG).St,
    segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j)) ω'
        (zex Pb b A n M fu Tl Sim κ mU mν mG hf z) =
      evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) ω' (ue (bt b.KL (c / b.P0) j))
def ExtOK (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)) : (k : ℕ) →
    segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) → Prop
  | 0, _ => True
  | k + 1, z =>
    ExtOK xe ue k (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).1 ∧
      ExtL Pb b O A n M fu Tl Sim κ mU mν mG c xe ue k
        (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).2
theorem lvStep (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)) (j : ℕ) (hj : j < a.L)
    (HL : LevR (m₁ := m₁) (m₂ := m₂) a Pb b n M fu c j xe) (hL8 : 8 * a.L ≤ 2 ^ w)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j))
    (hz : ExtL Pb b O A n M fu Tl Sim κ mU mν mG c xe ue j z)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue ω x) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG)
        (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j) ω z) ∨
      Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (restL b.P0 b.KL WOL.glue b.T c (j + 1))
        (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j) ω z) ∨
      GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c (j + 1) xe ue
        (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j) ω z)
        (cstep a.NP a.hNP (fun k => b.L.getD k [])
          (((pfD_sLev a O hw fP fC hLw hcC c hlay j).prog
            (cvL a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj z)).map liftH) x) := by
  by_cases hf : a.full c j = true
  · have H := HL.F0 hf
    have hfr := hfR j hj hf
    rw [segg_lvl_full Pb b O A n M fu Tl Sim κ mU mν mG hfr, cvL_full a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj hf]
    have hext := HL.ext hf
    cases hx : xe j
    · by_cases hT : c + 1 = b.T
      · have he : extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)] := by
          rw [hext, if_pos (Or.inl hT)]
        have e : ∀ ω', segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j)) ω'
            (zex Pb b A n M fu Tl Sim κ mU mν mG hfr z) =
            evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) ω'
              (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) he (zex Pb b A n M fu Tl Sim κ mU mν mG hfr z)).1 := by
          intro ω'
          rw [← segg_cast (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O he]
          rfl
        rw [e]
        exact lv_hor a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue H hx hT (HL.nsrc hf hx) he fC (hM j hj hf)
          (hfu j hj hf) (HL.cost hf) ω x hG _ _
      · have he : extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [] := by
          rw [hext, if_neg (by rw [hx]; simp [hT])]
        have e : ∀ ω', segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j)) ω'
            (zex Pb b A n M fu Tl Sim κ mU mν mG hfr z) = ω' := by
          intro ω'
          rw [← segg_cast (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O he]
          rfl
        rw [e]
        exact lv_noext a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue H hx he fC (hM j hj hf)
          (hfu j hj hf) (HL.cost hf) ω x hG _
    · have he : extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)] := by
        rw [hext, if_pos (Or.inr hx)]
      rw [hz hfr hx]
      exact lv_early a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue H hx (HL.src hf hx) he fC (hM j hj hf)
        (hfu j hj hf) (HL.cost hf) ω x hG _
  · have hf' : a.full c j = false := by simpa using hf
    rw [segg_lvl_emp Pb b O A n M fu Tl Sim κ mU mν mG (HL.emp hf'),
      cvL_emp a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj hf]
    exact Or.inr (Or.inr (lv_emp a Pb b O A n M fu Tl Sim κ mU mν mG c j xe ue hj hf' hL8 ω x hG))
theorem lvChain (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (HL : ∀ j < a.L, LevR (m₁ := m₁) (m₂ := m₂) a Pb b n M fu c j xe) (hL8 : 8 * a.L ≤ 2 ^ w) (hKL : a.L ≤ b.KL)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c 0 xe ue ω x) :
    ∀ (k : ℕ) (hk : k ≤ a.L)
      (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k)),
      ExtOK Pb b O A n M fu Tl Sim κ mU mν mG c xe ue k z →
      Bad (WPW Pb A n M fu Tl Sim κ mU mν mG)
          (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) ω z) ∨
        Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (restL b.P0 b.KL WOL.glue b.T c k)
          (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) ω z) ∨
        GoodLR a Pb b O A n M fu Tl Sim κ mU mν mG c k xe ue
          (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) ω z)
          (cstep a.NP a.hNP (fun k => b.L.getD k [])
            (((chainD a O hw fP fC hLw hcC c hlay k).prog
              (cvN a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k hk z)).map liftH) x)
  | 0, hk, z, _ => by
    right; right
    have e : cstep a.NP a.hNP (fun k => b.L.getD k [])
        (((chainD a O hw fP fC hLw hcC c hlay 0).prog
          (cvN a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu 0 hk z)).map liftH) x = x :=
      cstep_nil a.NP a.hNP _ x
    rw [e]
    exact hG
  | k + 1, hk, z, hz => by
    have hk' : k ≤ a.L := by omega
    have ih := lvChain xe ue HL hL8 hKL ω x hG k hk'
      (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).1 hz.1
    have e1 : segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c (k + 1)) ω z =
        segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k)
          (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) ω
            (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).1)
          (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).2 :=
      segg_sp (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) _ ω z
    have e2 : (chainD a O hw fP fC hLw hcC c hlay (k + 1)).prog
        (cvN a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu (k + 1) hk z) =
        (chainD a O hw fP fC hLw hcC c hlay k).prog
          (cvN a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k hk'
            (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).1) ++
        (pfD_sLev a O hw fP fC hLw hcC c hlay k).prog
          (cvL a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k (by omega)
            (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).2) := rfl
    rw [e1, e2, List.map_append, cstep_append]
    have hsup := lvl_supp Pb b O A n M fu Tl Sim κ mU mν mG c k
      (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) ω
        (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).1)
      (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).2
    rcases ih with hb | hd | hg
    · left
      exact bad_runF (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ _ hb _ hsup
    · right; left
      have e := restL_of_lt (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T c
        (by omega : k < b.KL)
      rw [e] at hd
      exact (doom_append (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ _ _).1 hd _ hsup
    · exact lvStep a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu xe ue k (by omega)
        (HL k (by omega)) hL8 _ hz.2 _ _ hg
end chain
section ueof
open Classical OblivHT OblivHT2 Headline.WAccF Headline.WRelR3
variable {m₁ m₂ : ℕ} (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w) (c : ℕ)
noncomputable def ztp {j : ℕ} (hf : fullR b.KL (c / b.P0) j = true)
    (he : extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)])
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    Fin (fu (bt b.KL (c / b.P0) j)) → Tape.Coin (M (bt b.KL (c / b.P0) j)) :=
  (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) he (zex Pb b A n M fu Tl Sim κ mU mν mG hf z)).1
theorem segg_ztp {j : ℕ} (hf : fullR b.KL (c / b.P0) j = true)
    (he : extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)])
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j))
    (ω' : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) :
    segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j)) ω'
        (zex Pb b A n M fu Tl Sim κ mU mν mG hf z) =
      evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext (bt b.KL (c / b.P0) j)) ω'
        (ztp Pb b A n M fu Tl Sim κ mU mν mG c hf he z) := by
  rw [← segg_cast (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O he]
  rfl
def UeC (xe : ℕ → Bool) (j i : ℕ) : Prop :=
  fullR b.KL (c / b.P0) j = true ∧ xe j = true ∧ bt b.KL (c / b.P0) j = i ∧
    extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)]
noncomputable def ueOf (xe : ℕ → Bool) : (k : ℕ) →
    segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) →
    (i : ℕ) → Fin (fu i) → Tape.Coin (M i)
  | 0, _ => fun _ => Classical.ofNonempty
  | k + 1, z => fun i =>
    if h : UeC b c xe k i then
      h.2.2.1 ▸ ztp Pb b A n M fu Tl Sim κ mU mν mG c h.1 h.2.2.2
        (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).2
    else ueOf xe k (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG)
      (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).1 i
theorem ueOf_pos (xe : ℕ → Bool) (k : ℕ)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c (k + 1)))
    (hC : UeC b c xe k (bt b.KL (c / b.P0) k)) :
    ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe (k + 1) z (bt b.KL (c / b.P0) k) =
      ztp Pb b A n M fu Tl Sim κ mU mν mG c hC.1 hC.2.2.2
        (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).2 :=
  dif_pos hC
theorem extOK_ueOf (xe : ℕ → Bool)
    (hex : ∀ j, fullR b.KL (c / b.P0) j = true → xe j = true →
      extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)]) :
    ∀ (k : ℕ) (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k))
      (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)),
      (∀ j < k, ∀ (_h : UeC b c xe j (bt b.KL (c / b.P0) j)),
        ue (bt b.KL (c / b.P0) j) = ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe k z (bt b.KL (c / b.P0) j)) →
      ExtOK Pb b O A n M fu Tl Sim κ mU mν mG c xe ue k z
  | 0, _, _, _ => trivial
  | k + 1, z, ue, hu => by
    refine ⟨extOK_ueOf xe hex k _ ue fun j hj h => ?_, fun hf hx ω' => ?_⟩
    · rw [hu j (by omega) h]
      show (if h' : UeC b c xe k (bt b.KL (c / b.P0) j) then _ else _) = _
      rw [dif_neg]
      rintro ⟨hfk, -, he, -⟩
      exact absurd (bt_inj hfk h.1 he) (by omega)
    · have he := hex k hf hx
      have hC : UeC b c xe k (bt b.KL (c / b.P0) k) := ⟨hf, hx, rfl, he⟩
      rw [hu k (by omega) hC, segg_ztp Pb b O A n M fu Tl Sim κ mU mν mG c hf he]
      rw [ueOf_pos Pb b A n M fu Tl Sim κ mU mν mG c xe k z hC]
end ueof
section lawgen
open Headline.WAccF
variable {K m₁ m₂ : ℕ} (P : WPar w K m₁ m₂)
theorem segν_cast {l l' : List (Ev P.Lab)} (h : l = l') :
    segν P l' = (segν P l).map (segCast P h) := by
  subst h; exact (PMF.map_id _).symm
theorem segCast_cancel {l l' : List (Ev P.Lab)} (h : l = l') (h' : l' = l) (z : segU P l') :
    segCast P h (segCast P h' z) = z := by
  subst h; rfl
theorem segν_cons2_map (e₁ e₂ : Ev P.Lab) (l : List (Ev P.Lab)) {α β : Type} (F : evU P e₂ → α)
    (G : segU P l → β) :
    (segν P (e₁ :: e₂ :: l)).map (fun q => (F q.2.1, G q.2.2)) = cp ((evν P e₂).map F) ((segν P l).map G) := by
  show ((evν P e₁).bind fun u => ((evν P e₂).bind fun t => (segν P l).map fun v => (t, v)).map fun v => (u, v)).map _ = _
  rw [PMF.map_bind]
  have h1 : ∀ a : evU P e₁, PMF.map (fun q : evU P e₁ × evU P e₂ × segU P l => (F q.2.1, G q.2.2))
      (PMF.map (fun v => (a, v)) ((evν P e₂).bind fun t => (segν P l).map fun v => (t, v))) =
      PMF.map (fun v : evU P e₂ × segU P l => (F v.1, G v.2))
        ((evν P e₂).bind fun t => (segν P l).map fun v => (t, v)) := fun a => by
    rw [PMF.map_comp]; rfl
  simp only [h1]
  rw [PMF.bind_const]
  unfold cp
  rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext t
  simp only [PMF.map_comp, Function.comp_def]
theorem segν_one_map (e : Ev P.Lab) {β : Type} (G : evU P e → β) :
    (segν P [e]).map (fun q => G q.1) = (evν P e).map G := by
  show ((evν P e).bind fun u => (PMF.pure ()).map fun v => (u, v)).map _ = _
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  rfl
theorem ext_law {l : List (Ev P.Lab)} {X : ℕ} (he : l = [Ev.ext X]) {β : Type} (F : evU P (Ev.ext X) → β) :
    (segν P l).map (fun r => F (segCast P he r).1) = (evν P (Ev.ext X)).map F := by
  subst he; exact segν_one_map P (Ev.ext X) F
theorem cp_shuffle {A B C D : Type} (μA : PMF A) (μB : PMF B) (μC : PMF C) (μD : PMF D) :
    (cp (cp μA μB) (cp μC μD)).map (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) = cp (cp μA μC) (cp μB μD) := by
  unfold cp
  simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.map_bind]
  congr 1; funext x
  rw [PMF.bind_comm]
theorem map_sp_comp (l₁ l₂ : List (Ev P.Lab)) {γ : Type} (G : segU P l₁ × segU P l₂ → γ) :
    (segν P (l₁ ++ l₂)).map (fun z => G (segSp P l₁ z)) = (cp (segν P l₁) (segν P l₂)).map G := by
  unfold cp
  rw [← segν_sp, PMF.map_comp]
  rfl
theorem heq_pmf {V V' : Type} (e : V = V') {ν : PMF V} {ν' : PMF V'} (h : HEq ν ν') :
    ν = ν'.map (cast e.symm) := by
  subst e; cases h; exact (PMF.map_id _).symm
theorem pmf_sub {α : Type} [Subsingleton α] (μ ν : PMF α) : μ = ν := by
  obtain ⟨x, hx⟩ := μ.support_nonempty
  have hμ : μ = PMF.pure x := by
    ext y; rw [Subsingleton.elim y x, PMF.pure_apply, if_pos rfl]
    have := μ.tsum_coe
    rw [tsum_eq_single x (fun z hz => absurd (Subsingleton.elim z x) hz)] at this
    exact this
  have hν : ν = PMF.pure x := by
    ext y; rw [Subsingleton.elim y x, PMF.pure_apply, if_pos rfl]
    have := ν.tsum_coe
    rw [tsum_eq_single x (fun z hz => absurd (Subsingleton.elim z x) hz)] at this
    exact this
  rw [hμ, hν]
end lawgen
section xshape
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
theorem sLevX_sk (c j : ℕ) (hj : j < a.L) (hx : ¬ p.xl c j = true) :
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j).V = Unit ∧
    HEq (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j).ν (PMF.pure ()) ∧
    HEq (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j).prog
      (pfD_sSkX a p O fP c j hj (by simpa using hx) (by omega)).prog := by
  unfold pfD_sLevX
  rw [PFormD.dite_pos _ _ hj]
  simp only [id]
  dsimp only [PFormD.ofEq]
  exact dite_neg_goal _ _ hx rfl HEq.rfl HEq.rfl
end xshape
section law
open Classical OblivHT OblivHT2 Headline.WAccF Headline.WRelR3
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (hw : 990 < 2 ^ w) (fP : ℕ) (fC fE : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) (c : ℕ)
  (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
  (hM : ∀ j < a.L, a.full c j = true → M (bt b.KL (c / b.P0) j) = a.Mc c j)
  (hfu : ∀ j < a.L, a.full c j = true → fu (bt b.KL (c / b.P0) j) = fC j)
  (hxf : ∀ j < a.L, p.xl (c + 1) j = true → a.full c j = true)
  (hxe : ∀ j < a.L, p.xl (c + 1) j = true →
    extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)])
  (hMe : ∀ j < a.L, p.xl (c + 1) j = true → M (bt b.KL (c / b.P0) j) = (cExt a p (c + 1) j).M)
  (hfue : ∀ j < a.L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j)
noncomputable abbrev dXn (k : ℕ) :=
  PFormD.chain a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (I16 (c + 1)) _ .spl (fun j => qi_I16 a _ (c + 1) j)
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE (c + 1)) k
noncomputable def dxL (j : ℕ) (hj : j < a.L)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE (c + 1) j).V :=
  if hx : p.xl (c + 1) j = true then
    cast (sLevX_xl a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx).1.symm
      ((), tc (hMe j hj hx) (hfue j hj hx)
        (ztp Pb b A n M fu Tl Sim κ mU mν mG c (hfR j hj (hxf j hj hx)) (hxe j hj hx) z))
  else cast (sLevX_sk a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx).1.symm ()
noncomputable def dxN : (k : ℕ) → k ≤ a.L →
    segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) →
    (dXn a p O hw fP fE hLw hcCE hlay c k).V
  | 0, _, _ => ()
  | k + 1, hk, z =>
    (dxN k (by omega) (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG)
        (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).1,
      dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue k (by omega)
        (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).2)
theorem cvL_cast (j : ℕ) (hj : j < a.L) (hf : a.full c j = true)
    (q : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.gl c j) :: Ev.lk (bt b.KL (c / b.P0) j) ::
      extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j))) :
    cvL (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj
        (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full (hfR j hj hf)).symm q) =
      cast (sLev_full (withR a p) O hw fP fC hLw hcC hlay c j hj hf).1.symm
        ((), tc (hM j hj hf) (hfu j hj hf) q.2.1) := by
  unfold cvL
  rw [dif_pos (show (withR a p).full c j = true from hf)]
  show cast _ ((), tc _ _ (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full (hfR j hj hf))
    (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full (hfR j hj hf)).symm q)).2.1) = _
  erw [segCast_cancel (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full (hfR j hj hf)) (lvl_full (hfR j hj hf)).symm q]
  rfl
theorem dxL_cast (j : ℕ) (hj : j < a.L) (hf : a.full c j = true)
    (q : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.gl c j) :: Ev.lk (bt b.KL (c / b.P0) j) ::
      extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j))) :
    dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue j hj
        (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full (hfR j hj hf)).symm q) =
      if hx : p.xl (c + 1) j = true then
        cast (sLevX_xl a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx).1.symm
          ((), tc (hMe j hj hx) (hfue j hj hx) (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (hxe j hj hx) q.2.2).1)
      else cast (sLevX_sk a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx).1.symm () := by
  unfold dxL
  by_cases hx : p.xl (c + 1) j = true
  · rw [dif_pos hx, dif_pos hx]
    show cast _ ((), tc _ _ (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (hxe j hj hx)
      (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full (hfR j hj (hxf j hj hx)))
        (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full (hfR j hj hf)).symm q)).2.2).1) = _
    erw [segCast_cancel (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full (hfR j hj (hxf j hj hx)))
      (lvl_full (hfR j hj hf)).symm q]
    rfl
  · rw [dif_neg hx, dif_neg hx]
theorem unif_cast_law {M M' : Machine w 990} {f f' : ℕ} (hM : M = M') (hf : f = f') {V : Type}
    (e : V = (Unit × (Fin f' → Tape.Coin M'))) :
    (PMF.uniformOfFintype (Fin f → Tape.Coin M)).map (fun t => cast e.symm ((), tc hM hf t)) =
      ((PMF.pure ()).bind fun u => (PMF.uniformOfFintype (Fin f' → Tape.Coin M')).map fun v => (u, v)).map
        (cast e.symm) := by
  rw [PMF.pure_bind, PMF.map_comp, ← map_tc hM hf, PMF.map_comp]
  rfl
theorem lvLaw1 (j : ℕ) (hj : j < a.L) :
    (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)).map
      (fun z => (cvL (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj z,
        dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue j hj z)) =
      cp (pfD_sLev (withR a p) O hw fP fC hLw hcC c hlay j).ν
        (pfD_sLevX a p O hw fP hlay fE hLw hcCE (c + 1) j).ν := by
  by_cases hf : a.full c j = true
  · have hfr := hfR j hj hf
    obtain ⟨e1, e2, -⟩ := sLev_full (withR a p) O hw fP fC hLw hcC hlay c j hj hf
    rw [heq_pmf e1 e2, segν_cast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full hfr).symm, PMF.map_comp]
    have hpt : ∀ q, ((fun z => (cvL (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj z,
        dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue j hj z)) ∘
          segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full hfr).symm) q =
        (cast e1.symm ((), tc (hM j hj hf) (hfu j hj hf) q.2.1),
          if hx : p.xl (c + 1) j = true then
            cast (sLevX_xl a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx).1.symm
              ((), tc (hMe j hj hx) (hfue j hj hx) (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (hxe j hj hx) q.2.2).1)
          else cast (sLevX_sk a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx).1.symm ()) := by
      intro q
      simp only [Function.comp]
      rw [cvL_cast a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj hf q,
        dxL_cast a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue j hj hf q]
    rw [show ((fun z => (cvL (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu j hj z,
        dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue j hj z)) ∘
          segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl_full hfr).symm) = _ from funext hpt]
    refine (segν_cons2_map (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.gl c j)) (Ev.lk (bt b.KL (c / b.P0) j))
      (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j))
      (fun t => cast e1.symm ((), tc (hM j hj hf) (hfu j hj hf) t))
      (fun r => if hx : p.xl (c + 1) j = true then
            cast (sLevX_xl a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx).1.symm
              ((), tc (hMe j hj hx) (hfue j hj hx) (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (hxe j hj hx) r).1)
          else cast (sLevX_sk a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx).1.symm ())).trans ?_
    congr 1
    · exact unif_cast_law (hM j hj hf) (hfu j hj hf) e1
    · by_cases hx : p.xl (c + 1) j = true
      · obtain ⟨e3, e4, -⟩ := sLevX_xl a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx
        have he := hxe j hj hx
        have h0 : (fun r : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j)) =>
            if hx' : p.xl (c + 1) j = true then
              cast (sLevX_xl a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx').1.symm
                ((), tc (hMe j hj hx') (hfue j hj hx') (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (hxe j hj hx') r).1)
            else cast (sLevX_sk a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx').1.symm ()) =
            fun r => cast e3.symm ((), tc (hMe j hj hx) (hfue j hj hx) (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) he r).1) :=
          funext fun r => dif_pos hx
        refine (congrArg (fun f => PMF.map f (segν (WPW Pb A n M fu Tl Sim κ mU mν mG)
            (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j)))) h0).trans
          ((ext_law (WPW Pb A n M fu Tl Sim κ mU mν mG) he
            (fun t => cast e3.symm ((), tc (hMe j hj hx) (hfue j hj hx) t))).trans ?_)
        refine Eq.trans ?_ (heq_pmf e3 e4).symm
        exact unif_cast_law (hMe j hj hx) (hfue j hj hx) e3
      · obtain ⟨e3, e4, -⟩ := sLevX_sk a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx
        have h0 : (fun r : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j)) =>
            if hx' : p.xl (c + 1) j = true then
              cast (sLevX_xl a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx').1.symm
                ((), tc (hMe j hj hx') (hfue j hj hx') (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) (hxe j hj hx') r).1)
            else cast (sLevX_sk a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx').1.symm ()) = fun _ => cast e3.symm () :=
          funext fun r => dif_neg hx
        refine (congrArg (fun f => PMF.map f (segν (WPW Pb A n M fu Tl Sim κ mU mν mG)
            (extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j)))) h0).trans ?_
        refine Eq.trans ?_ (heq_pmf e3 e4).symm
        exact (PMF.map_const _ _).trans (PMF.pure_map (cast e3.symm) ()).symm
  · have hx : ¬ p.xl (c + 1) j = true := fun hx => hf (hxf j hj hx)
    obtain ⟨e1, -, -⟩ := sLev_emp (withR a p) O hw fP fC hLw hcC hlay c j hj hf
    obtain ⟨e3, -, -⟩ := sLevX_sk a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx
    have : Subsingleton ((pfD_sLev (withR a p) O hw fP fC hLw hcC c hlay j).V ×
        (pfD_sLevX a p O hw fP hlay fE hLw hcCE (c + 1) j).V) := by
      rw [e1, e3]; infer_instance
    exact pmf_sub _ _
theorem lvLaw : ∀ (k : ℕ) (hk : k ≤ a.L),
    (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k)).map
      (fun z => (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k hk z,
        dxN a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue k hk z)) =
      cp (chainD (withR a p) O hw fP fC hLw hcC c hlay k).ν (dXn a p O hw fP fE hLw hcCE hlay c k).ν
  | 0, _ => by
    have : Subsingleton ((chainD (withR a p) O hw fP fC hLw hcC c hlay 0).V ×
        (dXn a p O hw fP fE hLw hcCE hlay c 0).V) := inferInstanceAs (Subsingleton (Unit × Unit))
    exact pmf_sub _ _
  | k + 1, hk => by
    have hk' : k ≤ a.L := by omega
    have hk1 : k < a.L := by omega
    have ih := lvLaw k hk'
    have h1 := lvLaw1 a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC fE hLw hcC hcCE hlay c hfR hM hfu hxf hxe hMe hfue
      k hk1
    have s1 := map_sp_comp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k)
      (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) (fun q => (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) (Prod.map (fun z => (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k hk' z,
          dxN a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue k hk' z)) (fun z => (cvL (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k hk1 z,
          dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue k hk1 z)) q))
    have s2 := (PMF.map_comp (Prod.map (fun z => (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k hk' z,
          dxN a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue k hk' z)) (fun z => (cvL (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k hk1 z,
          dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue k hk1 z))) (cp (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k)) (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k))) (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))).symm
    have s3 := congrArg (PMF.map (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))) (Headline.WRelR2.cp_map (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k)) (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k)) (fun z => (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k hk' z,
          dxN a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue k hk' z)) (fun z => (cvL (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu k hk1 z,
          dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue k hk1 z))).symm
    have s4 := congrArg (PMF.map (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))) (congrArg₂ cp ih h1)
    exact s1.trans (s2.trans (s3.trans (s4.trans (cp_shuffle _ _ _ _))))
end law
section accpart
open Classical OblivHT OblivHT2 Headline.WAccF Headline.WRelR3
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) (c : ℕ)
  (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
  (hM : ∀ j < a.L, a.full c j = true → M (bt b.KL (c / b.P0) j) = a.Mc c j)
  (hfu : ∀ j < a.L, a.full c j = true → fu (bt b.KL (c / b.P0) j) = fC j)
theorem accPart (nbB : ℕ) (HA : HypA a Pb b (NL := NL) c nbB) (hcT : c < b.T) (xe : ℕ → Bool)
    (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (HL : ∀ j < a.L, LevR (m₁ := m₁) (m₂ := m₂) a Pb b n M fu c j xe) (hL8 : 8 * a.L ≤ 2 ^ w) (hKL : b.KL = a.L)
    (HC : HypCR a Pb b c)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L))
    (hz : ExtOK Pb b O A n M fu Tl Sim κ mU mν mG c xe ue a.L z)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodB a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c ω x) :
    let ω1 := segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L)
      { ω with r := WOL.stA Pb A c ω.r } z
    let ω2 : (WPW Pb A n M fu Tl Sim κ mU mν mG).St := { ω1 with r := WOL.stB Pb c ω1.r }
    let x2 := cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR a c).map liftH)
      (cstep a.NP a.hNP (fun k => b.L.getD k [])
        (((chainD a O hw fP fC hLw hcC c hlay a.L).prog
          (cvN a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu a.L le_rfl z)).map liftH)
        (cstep a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A) :: (preA a c).map liftH) x))
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) ω2 ∨
      Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O
        (rbd b.P0 WOL.glue b.T c ++ restA b.P0 b.KL WOL.glue b.T (c + 1)) ω2 ∨
      GoodR a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue ω2 x2 := by
  intro ω1 ω2 x2
  have hG0 := goodLR_zero a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue _ _
    (goodA a Pb b O A n M fu Tl Sim κ mU mν mG c nbB HA hcT ω x hG)
  rcases lvChain a Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu xe ue HL hL8
      (le_of_eq hKL.symm) _ _ hG0 a.L le_rfl z hz with hb | hd | hg
  · left; exact hb
  · right; left
    have e := restL_K (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T c
    have e2 : restL (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T c a.L =
        restL (Lab := (WPW Pb A n M fu Tl Sim κ mU mν mG).Lab) b.P0 b.KL WOL.glue b.T c b.KL := by rw [hKL]
    rw [e2, e] at hd
    refine (doom_append (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ _ _).1 hd ω2 ?_
    show ω2 ∈ (runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O [Ev.env (WOL.WLab.gb c)] ω1).support
    rw [runF_env]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  · right; right
    exact goodR_of a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue HC _ _ hg
end accpart
end Headline.WRelR4
end
section
set_option autoImplicit false
namespace Headline.WRelR5
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild
variable {w : ℕ}
section xl
def StX (r r' : Regs w 1021) : Prop :=
  ∀ i : Fin (1021 + 3), 980 ≤ i.val → i ≠ pcR → i ≠ mdR → i ≠ gLo → i ≠ gHi → i ≠ lxR → r i = r' i
theorem stX_trans {r r' r'' : Regs w 1021} (h : StX r r') (h' : StX r' r'') : StX r r'' :=
  fun i a b c d e f => (h i a b c d e f).trans (h' i a b c d e f)
theorem setDS_hi (r : Regs w 1021) (s : DS w) (i : Fin (1021 + 3)) (h : 980 ≤ i.val) : setDS r s i = r i := by
  unfold setDS; rw [dif_neg (by omega)]
theorem gcnt_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : gcnt (nxL r j s) = gcnt r := by
  have e : ∀ i : Fin (1021 + 3), i = gLo ∨ i = gHi → nxL r j s i = r i := by
    intro i hi
    simp only [nxL, setPc, setLx]
    rcases hi with rfl | rfl <;>
      simp (config := {decide := true}) only [Function.update_apply, gLo, gHi, pcR, lxR, cR, if_false] <;>
      exact setDS_hi _ _ _ (by decide)
  unfold gcnt; rw [e gHi (Or.inr rfl), e gLo (Or.inl rfl)]
theorem stX_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : StX (nxL r j s) r := by
  intro i h1 h2 h3 h4 h5 h6
  simp only [nxL, setPc, setLx]
  rw [Function.update_of_ne h2, Function.update_of_ne h6, setDS_hi _ _ _ h1]
variable (NP : ℕ) (hNP : 0 < NP) (bP SpP : ℕ)
theorem ievl_itX (S : ℕ → Trace) (C xa0 xout j : ℕ) (hw : 1 ≤ w) (r : Regs w 1021) (m : Mem w) (t : Trace)
    (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (mL : Mem w) (i : ℕ) (hD : ∀ k : Fin NP, D k = mL k)
    (hA : xa0 + j < NP) (hg1 : ∀ e ∈ S i, e.2 < SpP) (hg2 : gcnt r + (S i).length ≤ C)
    (hpc : pcOf r + 1 < 2 ^ w) :
    ∃ r' ds' bh',
      (ievl NP hNP (itProg bP SpP C (qX xa0) (gX xout) j) (some (r, m, t), ds, bh) D S i).1 =
        (some (r', Function.update m (xout + j) (mL (xa0 + j)), t ++ (relT bP (S i) ++ [(true, xout + j)])),
          ds', bh') ∧
      (∀ k : Fin NP, (ievl NP hNP (itProg bP SpP C (qX xa0) (gX xout) j) (some (r, m, t), ds, bh) D S i).2.1 k =
        mL k) ∧
      StX r' r ∧ gcnt r' ≤ gcnt r + (S i).length ∧ r' lxR = Word.ofNat w (j + 1) ∧ pcOf r' = 0 ∧
      cntQ (itProg bP SpP C (qX (w := w) xa0) (gX xout) j) = 1 := by
  have hAR : AddrRun NP (qX (w := w) xa0 j) (getDS r) mL := by
    intro q hq
    simp only [qX, lexec, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact hA
  have hs : startU ((some (r, m, t), ds, bh) : CS w) = (some (r, m, t), getDS r, []) := rfl
  have e := ievl_dopProg NP hNP bP SpP S (qX xa0 j) C (some (r, m, t), ds, bh) D mL i hD (by rw [hs]; exact hAR)
  rw [hs] at e
  have hseg : seg S (qX (w := w) xa0 j) (getDS r) mL i = [(mL (xa0 + j), S i)] := rfl
  have hgk : gok SpP C (gcnt r) (seg S (qX (w := w) xa0 j) (getDS r) mL i) = true := by
    rw [hseg]; simp only [gok, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hg1, hg2⟩
  simp only at e
  rw [finD_ok bP SpP _ _ _ _ _ _ _ hgk] at e
  set R := dctl (qX (w := w) xa0 j) r (seg S (qX (w := w) xa0 j) (getDS r) mL i) with hR
  have hgR : getDS R = (lexec (qX (w := w) xa0 j) (getDS r) mL).1 :=
    getDS_dctl_seg hw S _ r mL i (allSt_qX xa0 j _ (bd_getDS r))
  have hhx : (getDS R).hx 0 = mL (xa0 + j) := by rw [hgR]; rfl
  obtain ⟨hst, hpcR, -⟩ := dctl_props (qX (w := w) xa0 j) r (seg S (qX (w := w) xa0 j) (getDS r) mL i)
    (by simpa [qX] using hpc)
  refine ⟨nxL R j (getDS R), (lexec (qX (w := w) xa0 j) (getDS r) mL).1,
    seg S (qX (w := w) xa0 j) (getDS r) mL i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold itProg
    rw [ievl_append_full, e.1]
    simp only [ievl, detU_some, Flat.glS, gX, hhx]
    simp only [hseg, trs, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
  · intro k
    unfold itProg
    rw [ievl_append_full]
    simp only [ievl]
    rw [e.2.1 k]; rfl
  · intro i h1 h2 h3 h4 h5 h6
    rw [stX_nxL R j _ i h1 h2 h3 h4 h5 h6]
    exact hst i h1 h2 h3 h4 h5
  · rw [gcnt_nxL]
    refine le_trans (gcnt_dctl_le _ _ _) ?_
    rw [hseg]; simp
  · simp only [nxL, setPc, setLx]
    rw [Function.update_of_ne (by decide), Function.update_self]
  · exact pc_nxL _ _ _
  · simp [itProg, cntQ_append, cntQ_dopProg, cntQ, qX, Dict.cnt]
def trX (bP xout j k i : ℕ) (S : ℕ → Trace) : Trace :=
  ((List.range k).map fun l => relT bP (S (i + l)) ++ [(true, xout + j + l)]).flatten
theorem wrX_zero (m mL : Mem w) (xa0 xout j : ℕ) : wrX m mL xa0 xout j 0 = m := by
  funext y; simp only [wrX]; rw [if_neg (by omega)]
theorem wrX_succ (m mL : Mem w) (xa0 xout j k : ℕ) :
    wrX (Function.update m (xout + j) (mL (xa0 + j))) mL xa0 xout (j + 1) k = wrX m mL xa0 xout j (k + 1) := by
  funext y; simp only [wrX]
  by_cases h1 : xout + (j + 1) ≤ y ∧ y < xout + (j + 1) + k
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : y = xout + j
    · subst h2; rw [Function.update_self, if_pos (by omega)]; congr 1; omega
    · rw [Function.update_of_ne h2, if_neg (by omega)]
theorem trX_succ (bP xout j k i : ℕ) (S : ℕ → Trace) :
    trX bP xout j (k + 1) i S = (relT bP (S i) ++ [(true, xout + j)]) ++ trX bP xout (j + 1) k (i + 1) S := by
  simp only [trX, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons, Nat.add_zero]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp]
  rw [show i + (l + 1) = i + 1 + l by omega, show xout + j + (l + 1) = xout + (j + 1) + l by omega]
theorem ievl_xl (S : ℕ → Trace) (C xa0 xout : ℕ) (hw : 1 ≤ w) : ∀ (k j : ℕ) (r : Regs w 1021) (m : Mem w)
    (t : Trace) (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (mL : Mem w) (i : ℕ),
    (∀ k : Fin NP, D k = mL k) → (∀ l < k, xa0 + j + l < NP) →
    gokT SpP C (gcnt r) ((List.range k).map fun l => S (i + l)) = true → pcOf r = 0 → j + k < 2 ^ w →
    ∃ r' ds' bh',
      (ievl NP hNP ((List.range' j k).flatMap (itProg bP SpP C (qX xa0) (gX xout))) (some (r, m, t), ds, bh)
          D S i).1 = (some (r', wrX m mL xa0 xout j k, t ++ trX bP xout j k i S), ds', bh') ∧
      (∀ k' : Fin NP, (ievl NP hNP ((List.range' j k).flatMap (itProg bP SpP C (qX xa0) (gX xout)))
          (some (r, m, t), ds, bh) D S i).2.1 k' = mL k') ∧
      StX r' r ∧ gcnt r' ≤ gcnt r + (((List.range k).map fun l => S (i + l)).map List.length).sum ∧
      (0 < k → r' lxR = Word.ofNat w (j + k)) ∧ pcOf r' = 0 ∧
      cntQ ((List.range' j k).flatMap (itProg bP SpP C (qX (w := w) xa0) (gX xout))) = k := by
  intro k
  induction k with
  | zero =>
    intro j r m t ds bh D mL i hD _ _ hpc _
    refine ⟨r, ds, bh, ?_, hD, fun _ _ _ _ _ _ _ => rfl, by simp, fun h => absurd h (by omega), hpc, rfl⟩
    simp [ievl, wrX_zero, trX]
  | succ k ih =>
    intro j r m t ds bh D mL i hD hA hg hpc hjk
    have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    simp only [List.range_succ_eq_map, List.map_cons, Nat.add_zero, gokT, Bool.and_eq_true,
      decide_eq_true_eq] at hg
    obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hg
    obtain ⟨r1, ds1, bh1, e1, e2, s1, g1, l1, p1, c1⟩ := ievl_itX NP hNP bP SpP S C xa0 xout j hw r m t ds bh D mL i hD
      (by simpa using hA 0 (by omega)) hg1 hg2 (by rw [hpc]; exact h1)
    have hrest : (List.map (fun l => S (i + l)) (List.map Nat.succ (List.range k))) =
        (List.range k).map fun l => S (i + 1 + l) := by
      simp only [List.map_map]; exact List.map_congr_left fun l _ => by simp only [Function.comp]; congr 1; omega
    rw [hrest] at hg3
    obtain ⟨r2, ds2, bh2, f1, f2, s2, g2, l2, p2, c2⟩ := ih (j + 1) r1 _ _ ds1 bh1 _ mL (i + 1) e2
      (fun l hl => by have := hA (l + 1) (by omega); omega)
      (gokT_mono SpP C _ _ _ (by omega) hg3) p1 (by omega)
    have hfl : (List.range' j (k + 1)).flatMap (itProg bP SpP C (qX (w := w) xa0) (gX xout)) =
        itProg bP SpP C (qX xa0) (gX xout) j ++ (List.range' (j + 1) k).flatMap (itProg bP SpP C (qX xa0) (gX xout)) := by
      rw [List.range'_succ, List.flatMap_cons]
    refine ⟨r2, ds2, bh2, ?_, ?_, stX_trans s2 s1, ?_, fun _ => ?_, p2, ?_⟩
    · rw [hfl, ievl_append_full, e1, c1, f1, wrX_succ, trX_succ, List.append_assoc]
    · intro k'
      rw [hfl, ievl_append_full, e1, c1]
      exact f2 k'
    · refine le_trans g2 ?_
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.sum_cons, hrest]
      simp only [Nat.add_zero]
      omega
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have : r2 = r1 := by
          have := f1
          simp only [List.range'_zero, List.flatMap_nil, ievl, Prod.mk.injEq, Option.some.injEq] at this
          exact this.1.1.symm
        rw [this, l1]
      · rw [l2 hk]; congr 1; omega
    · rw [hfl, cntQ_append, c1, c2]; omega
end xl
section gen
variable {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP} {N : Machine w 1021}
  {O : Oracle w}
theorem chainN_prog (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (n : ℕ → ℕ)
    (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md (n j)) (P : ℕ → List (PIns (CS w) w))
    (hP : ∀ j (v : (h j).V), (h j).prog v = P j) :
    ∀ k (v : (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).V),
      (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).prog v = (List.range k).flatMap P
  | 0, _ => rfl
  | k + 1, v => by
    show (PFormD.chainN bP SpP sbP MP fP NP hNP I s md hI n h k).prog v.1 ++ (h k).prog v.2 = _
    rw [chainN_prog I s md hI n h P hP k v.1, hP k v.2, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
theorem dite_prog {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) (X : List (PIns (CS w) w))
    (h1 : ∀ h v, (d1 h).prog v = X) (h2 : ∀ h v, (d2 h).prog v = X) :
    ∀ v, (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo n d1 d2).prog v = X := by
  by_cases hc : c
  · rw [PFormD.dite_pos d1 d2 hc]; exact h1 hc
  · rw [PFormD.dite_neg d1 d2 hc]; exact h2 hc
end gen
section loop
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
  (N : Machine w 1021) (O : Oracle w) (C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
  (n : ℕ) (InP : Regs w 1021 → Prop)
  (hInP : ∀ r r', Stab r r' → InP r' → InP r) (hInX : ∀ r i, InP r → InP (setLx r i))
  (hlen : ∀ j < n, (q j).length < 2 ^ w) (hn : n < 2 ^ w)
  (hst : ∀ j r, j < n → InP r → lxOf r = j → (pcOf r < (q j).length ∨ mdOf r = 1) →
    N.step r = dopOp MP bP SpP C NP hNP (q j) r)
  (hgl : ∀ j r, j < n → InP r → lxOf r = j → pcOf r = (q j).length → mdOf r = 0 →
    N.step r = glOp (g j) j r)
  (hw : 1 ≤ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ j < n, ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (q j) s)
theorem loop_prog (hPhi : ∀ r r', PForm.HiEq r r' → InP r → InP r') (hG : ∀ j < n, GAv bP SpP sbP (g j))
  (v : (PFormD.loop bP SpP sbP MP fP NP hNP hdis N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI hPhi hG).V) :
  (PFormD.loop bP SpP sbP MP fP NP hNP hdis N O C q g n InP hInP hInX hlen hn hst hgl hw hC hI hPhi hG).prog v =
    (List.range n).flatMap (itProg bP SpP C q g) := by
  revert v
  unfold PFormD.loop
  dsimp only [PFormD.congr, PFormD.cnt_eq, id]
  intro v
  refine (chainN_prog _ _ _ _ _ _ (fun j => if j < n then itProg bP SpP C q g j else [PIns.up fun x => (none, x.2)])
    ?_ n v).trans ?_
  · intro j
    refine dite_prog _ _ _ (fun hj v => ?_) (fun hj v => ?_)
    · exact Eq.trans rfl (if_pos hj).symm
    · exact Eq.trans rfl (if_neg hj).symm
  · refine List.flatMap_congr fun j hj => ?_
    rw [if_pos (List.mem_range.1 hj)]
end loop
section shapes
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) (c : ℕ)
theorem sEntR_prog (v : (pfD_sEntR a p O hw fP c).V) :
    (pfD_sEntR a p O hw fP c).prog v = [PIns.up (detU fun r m => (r10U r, m, []))] := rfl
theorem sXe_prog (v : (pfD_sXe a p O hw fP c).V) :
    (pfD_sXe a p O hw fP c).prog v = [PIns.up (detU fun r m => (setLx (setPh r 13) 0, m, []))] := rfl
theorem sSpR_prog (v : (pfD_sSpR a p O hw fP c hdis).V) :
    (pfD_sSpR a p O hw fP c hdis).prog v =
      [PIns.up (detU fun r m => (spR (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))] := rfl
theorem sCAe_prog (v : (pfD_sCAe a p O hw fP c).V) :
    (pfD_sCAe a p O hw fP c).prog v = [PIns.up (detU fun r m => (setLv (setLx (setPh r 16) 0) 0, m, []))] := rfl
theorem sXEnd_prog (v : (pfD_sXEnd a p O hw fP c).V) :
    (pfD_sXEnd a p O hw fP c).prog v = [PIns.up (detU fun r m => (xlU a p r, m, []))] := rfl
theorem sCBe_prog (v : (pfD_sCBe a p O hw fP c).V) :
    (pfD_sCBe a p O hw fP c).prog v = [PIns.up (detU fun r m => (setLx (setPh r 21) 0, m, []))] := rfl
theorem sCA_prog (H : COk (p.cA c)) (hg : ∀ g ∈ p.cA c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i))
    (v : (pfD_sCA a p O hw fP c H hg).V) :
    (pfD_sCA a p O hw fP c H hg).prog v =
      [PIns.up (detU fun r m => (PerfORAM.EmbedR.setIdx (cpreR 14 r) (p.cA c).length,
        OblivCircuit.Circuit.run (p.cA c) v m, [] ++ PerfORAM.EmbedR.circTrace (p.cA c)))] := rfl
theorem sCB_prog (H : COk (p.cB c)) (hg : ∀ g ∈ p.cB c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i))
    (v : (pfD_sCB a p O hw fP c H hg).V) :
    (pfD_sCB a p O hw fP c H hg).prog v =
      [PIns.up (detU fun r m => (PerfORAM.EmbedR.setIdx (cpreR 19 r) (p.cB c).length,
        OblivCircuit.Circuit.run (p.cB c) v m, [] ++ PerfORAM.EmbedR.circTrace (p.cB c)))] := rfl
end shapes
section run1
variable (NP : ℕ) (hNP : 0 < NP)
theorem ievl_detU1 (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (r : Regs w 1021) (m : Mem w)
    (t : Trace) (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl NP hNP [PIns.up (detU d)] (some (r, m, t), ds, bh) D S i =
      ((some ((d r m).1, (d r m).2.1, t ++ (d r m).2.2), ds, bh), D, [], []) := rfl
theorem pcD_some (O : Oracle w) (c : GCallS w 990) (f : ℕ)
    (pre post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (t : Fin f → Tape.Coin c.M)
    (rh : Regs w 1021) (mh : Mem w) (ri : Regs w 990) (mi : Mem w) (ti : Trace)
    (hd : Tape.detRun c.M O f t (rd hC9 (pre rh mh).1) (view c.base c.Sp (pre rh mh).2.1) = some (ri, mi, ti))
    (hg1 : ∀ e ∈ ti, e.2 < c.Sp) (hg2 : gcnt (pre rh mh).1 + ti.length ≤ c.C) :
    pcD O c f pre post t rh mh =
      some ((post (gpost c (pre rh mh).1 ri ti.length) (merge c.base c.Sp (pre rh mh).2.1 mi)).1,
        (post (gpost c (pre rh mh).1 ri ti.length) (merge c.base c.Sp (pre rh mh).2.1 mi)).2.1,
        (pre rh mh).2.2 ++ (relT c.base ti ++
          (post (gpost c (pre rh mh).1 ri ti.length) (merge c.base c.Sp (pre rh mh).2.1 mi)).2.2)) := by
  unfold pcD; rw [hd]; simp only; rw [if_pos ⟨hg1, hg2⟩]
end run1
end Headline.WRelR5
end
section
set_option autoImplicit false
namespace Headline.WRelGM
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg Headline.Frame CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild Headline.WRelR3
variable {w : ℕ}
section gm
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon a p m₁ m₂) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
def DM (c : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (D : Fin a.NP → Word w) (mh : Mem w) : Prop :=
  ∃ (mL : Mem w) (σ : ℕ → ℕ → Bool) (St : ℕ → (Fin m₁ → OblivHT.Elem w) × (Fin m₂ → OblivHT.Elem w)),
    (∀ j : Fin a.NP, D j = mL j) ∧
    Rep mL b.lv (b.cDf c + 1) b.bB (b.nEf c) (ω.r.V ++ arr mL b.bB (b.nEf c)) ∧
    (∀ e ∈ ω.r.V, tagSt (e 1) = 0) ∧
    BOk a.L (a.full c) St σ (arr mL b.bB (b.nEf c)) ∧
    (∀ j < a.L, a.full c j = true → ∀ x, ω.sl (bt b.KL (c / b.P0) j) = .real x → St j = (x.S₁, x.S₂)) ∧
    (∀ j < a.L, a.full c j = true → MarkInv Pb (bt b.KL (c / b.P0) j) ω.r.lg (c / b.P0 * b.P0) (σ j)) ∧
    ∃ (mx : Mem w) (tA : OblivCircuit.Circuit.Tape (p.cA (c + 1))),
      arr mx (p.xout + R.xB) (R.nEo (c + 1)) = arr mL b.bB (b.nEf c) ∧
      (∀ k, (vImg a p R (c + 1) mx).find? (fk k) = (ω.r.V ++ arr mL b.bB (b.nEf c)).find? (fk k)) ∧
      arr mh R.d2 (R.n2 (c + 1)) = arr (OblivCircuit.Circuit.run (p.cA (c + 1)) tA mx) R.d2 (R.n2 (c + 1))
def VLog (P0 c : ℕ) (r : WOL.WR w) : Prop :=
  ∀ k, k < 2 ^ w - 1 → ((∃ e ∈ r.V, key e = k) ↔ ∃ q ∈ r.lg, c / P0 * P0 ≤ q.1 ∧ q.1 < c + 1 ∧ q.2 = k)
def GoodM (c : ℕ) (u : mU ((c + 1) / b.P0)) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) : Prop :=
  ∃ (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w),
    x.1.2 = (some (rh, mh, t), ds, bh) ∧
    x.1.1 = ω.r.h ∧ ω.r.c = c + 1 ∧ Z 21 (c + 1) rh ∧
    x.2.2 = ω.r.ip ∧ ω.r.ip = b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + Pb.nA c ∧ ω.r.L = b.L ∧
    pgcnt rh ≤ sumLen b.L x.2.2 ∧ t = ω.r.tr ∧ rh anR = ω.r.an ∧
    DM a p R Pb b A n M fu Tl Sim κ mU mν mG c ω x.2.1 mh ∧
    MrgM a p Pb b A n M fu Tl Sim κ mU mν mG c u ω mh ∧
    (∀ j < a.L, a.full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) → c + 1 < b.T →
      SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j ω mh) ∧
    (∀ q ∈ ω.r.lg, q.1 ≤ c) ∧ VLog b.P0 c ω.r
end gm
end Headline.WRelGM
end
section
set_option autoImplicit false
namespace Headline.WRelR6
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild Headline.WRelR5
variable {w : ℕ}
section ext1
variable (a : APar w) (p : RPar w)
noncomputable def preE (j : ℕ) (r : Regs w 1021) (m : Mem w) : Regs w 1021 × Mem w × Trace :=
  (ldE (setLx (ldW (a.csb j) r m 990) 990), m, ldTr (a.csb j) 990)
def postE (r : Regs w 1021) (m : Mem w) : Regs w 1021 × Mem w × Trace := (r, m, [])
theorem rd_preE (j : ℕ) (r : Regs w 1021) (m : Mem w) (xr : Regs w 990)
    (hxr : ∀ k : Fin (990 + 3), 3 ≤ k.val → xr k = m (a.csb j + (k.val - 3))) :
    rd hC9 (preE a j r m).1 = setIn xr OblivHT.extractCmd := by
  simp only [preE, ldE]
  rw [rd_setG hC9 (le_refl 990), WRelF.rd_setPh', WRelF.rd_setIn']
  funext i
  simp only [setIn]
  split_ifs with hi
  · rfl
  rw [rd_setLx]
  simp only [rd, ldW, Fin.val_castLE]
  rw [if_pos ⟨by omega, by have := i.isLt; omega⟩, hxr i (by omega)]
theorem gcnt_preE (j : ℕ) (r : Regs w 1021) (m : Mem w) : gcnt (preE a j r m).1 = 0 := by
  simp only [preE, ldE]; exact gcnt_setG _ 0 (by positivity)
theorem pcD_ext (O : Oracle w) (c' j : ℕ) (fE : ℕ → ℕ) (τ : Fin (fE j) → Tape.Coin (cExt a p c' j).M)
    (r : Regs w 1021) (m : Mem w) (xr : Regs w 990) (xm : Mem w)
    (hxr : ∀ k : Fin (990 + 3), 3 ≤ k.val → xr k = m (a.csb j + (k.val - 3)))
    (hxm : xm = view (a.cbase j) (a.cSp j) m) (r3 : Regs w 990) (mem3 : Mem w) (te : Trace)
    (hd : Tape.detRun (cExt a p c' j).M O (fE j) τ (setIn xr OblivHT.extractCmd) xm = some (r3, mem3, te))
    (hg1 : ∀ e ∈ te, e.2 < a.cSp j) (hg2 : te.length ≤ p.cCE j) :
    pcD O (cExt a p c' j) (fE j) (preE a j) postE τ r m =
      some (gpost (cExt a p c' j) (preE a j r m).1 r3 te.length, merge (a.cbase j) (a.cSp j) m mem3,
        ldTr (a.csb j) 990 ++ relT (a.cbase j) te) := by
  have hd' : Tape.detRun (cExt a p c' j).M O (fE j) τ (rd hC9 (preE a j r m).1)
      (view (cExt a p c' j).base (cExt a p c' j).Sp (preE a j r m).2.1) = some (r3, mem3, te) := by
    have e : view (cExt a p c' j).base (cExt a p c' j).Sp (preE a j r m).2.1 = xm := hxm.symm
    rw [rd_preE a j r m xr hxr, e]; exact hd
  rw [pcD_some O (cExt a p c' j) (fE j) (preE a j) postE τ r m r3 mem3 te hd' hg1
    (by rw [gcnt_preE]; show 0 + te.length ≤ p.cCE j; omega)]
  simp [postE, preE, cExt]
def HF (r' r : Regs w 1021) : Prop :=
  ∀ i : Fin (1021 + 3), 993 ≤ i.val → i ≠ phR → i ≠ lxR → i ≠ lvR → i ≠ gLo → i ≠ gHi → r' i = r i
theorem hf_refl (r : Regs w 1021) : HF r r := fun _ _ _ _ _ _ _ => rfl
theorem hf_trans {r r' r'' : Regs w 1021} (h : HF r'' r') (h' : HF r' r) : HF r'' r :=
  fun i a b c d e f => (h i a b c d e f).trans (h' i a b c d e f)
theorem hf_setPh (r : Regs w 1021) (k : ℕ) : HF (setPh r k) r := by
  intro i _ h _ _ _ _; simp only [setPh]; rw [Function.update_of_ne h]
theorem hf_setLv (r : Regs w 1021) (k : ℕ) : HF (setLv r k) r := by
  intro i _ _ _ h _ _; simp only [setLv]; rw [Function.update_of_ne h]
theorem hf_gpostE (c' j : ℕ) (r : Regs w 1021) (m : Mem w) (r3 : Regs w 990) (k : ℕ) :
    HF (gpost (cExt a p c' j) (preE a j r m).1 r3 k) r := by
  intro i h0 h1 h2 h3 h4 h5
  simp only [gpost, cExt, preE, ldE, setLx, setLv, setPh, setG]
  rw [Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h1,
    Function.update_of_ne h5, Function.update_of_ne h4, ext_hi _ _ _ (by omega),
    Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h1]
  simp only [setIn]
  rw [dif_neg (by omega), Function.update_of_ne h2]
  simp only [ldW]
  rw [if_neg (by omega)]
theorem preE_hi (j : ℕ) (r : Regs w 1021) (m : Mem w) (i : Fin (1021 + 3)) (h0 : 993 ≤ i.val)
    (h1 : i ≠ phR) (h2 : i ≠ lxR) (h4 : i ≠ gLo) (h5 : i ≠ gHi) : (preE a j r m).1 i = r i := by
  simp only [preE, ldE, setLx, setPh, setG]
  rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h1]
  simp only [setIn]
  rw [dif_neg (by omega), Function.update_of_ne h2]
  simp only [ldW]
  rw [if_neg (by omega)]
theorem lvX (j : ℕ) (r : Regs w 1021) (m : Mem w) (r3 : Regs w 990) (k : ℕ) :
    setG (ext (preE a j r m).1 r3) k lvR = r lvR := by
  simp only [setG]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), ext_hi _ _ _ (by decide)]
  exact preE_hi a j r m lvR (by decide) (by decide) (by decide) (by decide) (by decide)
theorem ph_gpostE (c' j : ℕ) (r : Regs w 1021) (m : Mem w) (r3 : Regs w 990) (k : ℕ) (hw : 16 < 2 ^ w) :
    phOf (gpost (cExt a p c' j) (preE a j r m).1 r3 k) = 16 := by
  simp only [gpost, cExt]
  unfold phOf
  rw [ph_setLx]
  exact (ph_setLv _ _).trans (ph_set _ hw)
theorem lv_gpostE (c' j : ℕ) (r : Regs w 1021) (m : Mem w) (r3 : Regs w 990) (k : ℕ)
    (hl : lvOf r + 1 < 2 ^ w) :
    lvOf (gpost (cExt a p c' j) (preE a j r m).1 r3 k) = lvOf r + 1 := by
  have e : lvOf (setG (ext (preE a j r m).1 r3) (gcnt (preE a j r m).1 + k)) = lvOf r := by
    unfold lvOf; rw [lvX]
  simp only [gpost, cExt]
  rw [e]
  have e2 : ∀ Y : Regs w 1021, lvOf (setLx Y 0) = lvOf Y := fun Y => by
    unfold lvOf; simp only [setLx]; rw [Function.update_of_ne (by decide)]
  rw [e2, lv_set _ hl]
end ext1
section chain
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c' : ℕ)
theorem levProg_xl (j : ℕ) (hj : j < a.L) (hx : p.xl c' j = true)
    (v : (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' j).V) :
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' j).prog v =
      [PIns.up (detU fun r m => (xlU a p r, m, []))] ++
        [PIns.up (pcU O (cExt a p c' j) (fE j) (preE a j) postE (xtp a p O hw fP hlay fE hLw hcCE c' j hj hx v))] := by
  obtain ⟨e, -, h⟩ := WRelR4.sLevX_xl a p O hw fP hlay fE hLw hcCE c' j hj hx
  have := WRelR4.heq_cast_app e h (cast e v)
  rw [cast_cast, cast_eq] at this
  rw [this]; rfl
theorem levProg_sk (j : ℕ) (hj : j < a.L) (hx : ¬ p.xl c' j = true)
    (v : (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' j).V) :
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' j).prog v = [PIns.up (detU fun r m => (xlU a p r, m, []))] := by
  obtain ⟨e, -, h⟩ := WRelR4.sLevX_sk a p O hw fP hlay fE hLw hcCE c' j hj hx
  have := WRelR4.heq_cast_app e h (cast e v)
  rw [cast_cast, cast_eq] at this
  rw [this]; rfl
theorem xtN_lt (k : ℕ) (v : (dXc a p O hw fP hlay fE hLw hcCE c' (k + 1)).V) (j : ℕ) (hj : j < a.L)
    (hx : p.xl c' j = true) (hjk : j < k) :
    xtN a p O hw fP hlay fE hLw hcCE c' (k + 1) v j hj hx = xtN a p O hw fP hlay fE hLw hcCE c' k v.1 j hj hx := by
  show (if h : k = j then _ else _) = _
  rw [dif_neg (by omega)]
theorem xtN_eq (k : ℕ) (v : (dXc a p O hw fP hlay fE hLw hcCE c' (k + 1)).V) (hj : k < a.L)
    (hx : p.xl c' k = true) :
    xtN a p O hw fP hlay fE hLw hcCE c' (k + 1) v k hj hx = xtp a p O hw fP hlay fE hLw hcCE c' k hj hx v.2 := by
  show (if h : k = k then _ else _) = _
  rw [dif_pos rfl]
theorem hf_ctr {r' r : Regs w 1021} (h : HF r' r) : ctrOf r' = ctrOf r := by
  have e1 : r' ctLo = r ctLo := h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 : r' ctHi = r ctHi := h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold ctrOf; rw [e1, e2]
theorem xlU_xl (r : Regs w 1021) (hl : lvOf r < a.L) (hx : p.xl (ctrOf r) (lvOf r) = true) :
    xlU a p r = setPh r 17 := by
  simp only [xlU, if_pos hl, hx, if_true]
theorem xlU_sk (r : Regs w 1021) (hl : lvOf r < a.L) (hx : ¬ p.xl (ctrOf r) (lvOf r) = true) :
    xlU a p r = setLv r (lvOf r + 1) := by
  simp only [xlU, if_pos hl]; rw [if_neg hx]
def trN (te : ℕ → Trace) (k : ℕ) : Trace :=
  ((List.range k).filter fun j => p.xl c' j).flatMap fun j => ldTr (a.csb j) 990 ++ relT (a.cbase j) (te j)
theorem trN_succ (te : ℕ → Trace) (k : ℕ) :
    trN a p c' te (k + 1) = trN a p c' te k ++
      (if p.xl c' k = true then ldTr (a.csb k) 990 ++ relT (a.cbase k) (te k) else []) := by
  unfold trN
  rw [List.range_succ, List.filter_append, List.flatMap_append]
  by_cases hx : p.xl c' k = true
  · simp [hx]
  · simp [hx]
theorem mrgN_lev (hL : WRelF.LayL a) (m0 : Mem w) (mem3 : ℕ → Mem w) :
    ∀ k j, k ≤ j → ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j → mrgN a p c' m0 mem3 k y = m0 y
  | 0, _, _, _, _, _ => rfl
  | k + 1, j, hkj, y, h1, h2 => by
    have ih := mrgN_lev hL m0 mem3 k j (by omega) y h1 h2
    simp only [mrgN]
    split_ifs
    · simp only [merge]
      have := hL.2 j k (by omega) y h1 h2
      have := hL.1 k
      rw [if_neg (by omega)]; exact ih
    · exact ih
theorem ievl_levX (r : Regs w 1021) (m : Mem w) (t : Trace) (ds : DS w) (bh : Hist w) (D : Fin a.NP → Word w)
    (S : ℕ → Trace) (i j : ℕ) (τ : Fin (fE j) → Tape.Coin (cExt a p c' j).M) :
    ievl a.NP a.hNP ([PIns.up (detU fun r m => (xlU a p r, m, []))] ++
        [PIns.up (pcU O (cExt a p c' j) (fE j) (preE a j) postE τ)]) (some (r, m, t), ds, bh) D S i =
      (((pcD O (cExt a p c' j) (fE j) (preE a j) postE τ (xlU a p r) m).map
        fun y => (y.1, y.2.1, t ++ [] ++ y.2.2), ds, bh), D, [], []) := rfl
theorem ievl_dX (hL : WRelF.LayL a) (r0 : Regs w 1021) (m0 : Mem w) (t0 : Trace) (ds : DS w) (bh : Hist w)
    (D : Fin a.NP → Word w) (S : ℕ → Trace) (xr r3 : ℕ → Regs w 990) (mem3 : ℕ → Mem w) (te : ℕ → Trace)
    (hph : phOf r0 = 16) (hlv0 : lvOf r0 = 0) (hct : ctrOf r0 = c') :
    ∀ (k : ℕ) (hk : k ≤ a.L) (v : (dXc a p O hw fP hlay fE hLw hcCE c' k).V) (i : ℕ),
      (∀ j (hj : j < k) (hx : p.xl c' j = true),
        (∀ q : Fin (990 + 3), 3 ≤ q.val → xr j q = m0 (a.csb j + (q.val - 3))) ∧
        Tape.detRun (cExt a p c' j).M O (fE j) (xtN a p O hw fP hlay fE hLw hcCE c' k v j (by omega) hx)
          (setIn (xr j) OblivHT.extractCmd) (view (a.cbase j) (a.cSp j) m0) = some (r3 j, mem3 j, te j) ∧
        (∀ e ∈ te j, e.2 < a.cSp j) ∧ (te j).length ≤ p.cCE j) →
      ∃ rk, ievl a.NP a.hNP ((dXc a p O hw fP hlay fE hLw hcCE c' k).prog v) (some (r0, m0, t0), ds, bh) D S i =
          ((some (rk, mrgN a p c' m0 mem3 k, t0 ++ trN a p c' te k), ds, bh), D, [], []) ∧
        phOf rk = 16 ∧ lvOf rk = k ∧ HF rk r0 := by
  intro k
  induction k with
  | zero =>
    intro _ v i _
    refine ⟨r0, ?_, hph, hlv0, hf_refl r0⟩
    simp [trN, mrgN]; rfl
  | succ k ih =>
    intro hk v i hX
    obtain ⟨rk, e1, hp1, hl1, hf1⟩ := ih (by omega) v.1 i (fun j hj hx => by
      have := hX j (by omega) hx
      rwa [xtN_lt a p O hw fP hlay fE hLw hcCE c' k v j _ hx hj] at this)
    have hprog : (dXc a p O hw fP hlay fE hLw hcCE c' (k + 1)).prog v =
        (dXc a p O hw fP hlay fE hLw hcCE c' k).prog v.1 ++
          (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' k).prog v.2 := rfl
    have hkL : k < a.L := by omega
    have hctk : ctrOf rk = c' := (hf_ctr hf1).trans hct
    rw [hprog, ievl_append_full, e1]
    by_cases hx : p.xl c' k = true
    · rw [levProg_xl a p O hw fP hlay fE hLw hcCE c' k hkL hx, ievl_levX,
        xlU_xl a p rk (by rw [hl1]; exact hkL) (by rw [hl1, hctk]; exact hx)]
      obtain ⟨hxr, hd, hg1, hg2⟩ := hX k (by omega) hx
      rw [xtN_eq a p O hw fP hlay fE hLw hcCE c' k v hkL hx] at hd
      have hm := mrgN_lev a p c' hL m0 mem3 k k le_rfl
      have hxr' : ∀ q : Fin (990 + 3), 3 ≤ q.val → xr k q = mrgN a p c' m0 mem3 k (a.csb k + (q.val - 3)) := by
        intro q hq
        have := hL.1 k
        rw [hm _ (by omega) (by have := q.isLt; omega)]; exact hxr q hq
      have hxm : view (a.cbase k) (a.cSp k) m0 = view (a.cbase k) (a.cSp k) (mrgN a p c' m0 mem3 k) := by
        funext y; simp only [view]
        split_ifs with hy
        · have := hL.1 k
          rw [hm _ (by omega) (by omega)]
        · rfl
      rw [pcD_ext a p O c' k fE _ (setPh rk 17) (mrgN a p c' m0 mem3 k) (xr k) _ hxr' hxm (r3 k) (mem3 k) (te k) hd hg1 hg2]
      have hlk : lvOf (setPh rk 17) + 1 < 2 ^ w := by rw [lv_setPh, hl1]; omega
      refine ⟨gpost (cExt a p c' k) (preE a k (setPh rk 17) (mrgN a p c' m0 mem3 k)).1 (r3 k) (te k).length,
        ?_, ph_gpostE a p c' k _ _ _ _ (by omega), ?_,
        hf_trans (hf_gpostE a p c' k _ _ _ _) (hf_trans (hf_setPh rk 17) hf1)⟩
      · simp only [Option.map_some, mrgN, hx, if_true, trN_succ, List.append_nil, List.nil_append,
          List.append_assoc]
      · rw [lv_gpostE a p c' k _ _ _ _ hlk, lv_setPh, hl1]
    · rw [levProg_sk a p O hw fP hlay fE hLw hcCE c' k hkL hx, ievl_up, ievl_nil, detU_some,
        xlU_sk a p rk (by rw [hl1]; exact hkL) (by rw [hl1, hctk]; exact hx)]
      refine ⟨setLv rk (lvOf rk + 1), ?_, by rw [ph_setLv]; exact hp1, ?_, hf_trans (hf_setLv rk _) hf1⟩
      · simp only [mrgN, hx, if_false, Bool.false_eq_true, trN_succ, List.append_nil, List.nil_append]
      · rw [lv_set _ (by rw [hl1]; omega), hl1]
end chain
section kf
def KF (r' r : Regs w 1021) : Prop :=
  r' deadR = r deadR ∧ r' ctLo = r ctLo ∧ r' ctHi = r ctHi ∧ r' anR = r anR
theorem kf_trans {r r' r'' : Regs w 1021} (h : KF r'' r') (h' : KF r' r) : KF r'' r :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩
theorem kf_upd (r : Regs w 1021) (i : Fin (1021 + 3)) (v : Word w) (h1 : i ≠ deadR) (h2 : i ≠ ctLo)
    (h3 : i ≠ ctHi) (h4 : i ≠ anR) : KF (Function.update r i v) r :=
  ⟨Function.update_of_ne h1.symm _ _, Function.update_of_ne h2.symm _ _, Function.update_of_ne h3.symm _ _,
    Function.update_of_ne h4.symm _ _⟩
theorem kf_of_hf {r' r : Regs w 1021} (h : HF r' r) : KF r' r :=
  ⟨h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
theorem kf_of_stX {r' r : Regs w 1021} (h : StX r' r) : KF r' r :=
  ⟨h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
theorem kf_ok {c : ℕ} {r' r : Regs w 1021} (h : KF r' r) (ho : Ok c r) : Ok c r' := by
  refine ⟨fun hd => ho.1 ?_, ?_⟩
  · unfold IsDead at *; rwa [h.1] at hd
  · rw [← ho.2]; unfold ctrOf; rw [h.2.1, h.2.2.1]
theorem kf_setPh (r : Regs w 1021) (k : ℕ) : KF (setPh r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_setLx (r : Regs w 1021) (k : ℕ) : KF (setLx r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_setLv (r : Regs w 1021) (k : ℕ) : KF (setLv r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_setPc (r : Regs w 1021) (k : ℕ) : KF (setPc r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_setMd (r : Regs w 1021) (k : ℕ) : KF (setMd r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_r10U (r : Regs w 1021) : KF (r10U r) r := by
  unfold r10U
  exact kf_trans (kf_setMd _ _) (kf_trans (kf_setPc _ _) (kf_trans (kf_setLx _ _) (kf_setPh _ _)))
theorem kf_saveG (r : Regs w 1021) : KF (saveG r) r := by
  unfold saveG
  exact kf_trans (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
    (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
theorem kf_spR (r : Regs w 1021) : KF (spR r) r := by
  unfold spR
  exact kf_trans (kf_setPh _ _) (kf_trans (kf_setLx _ _) (kf_saveG _))
theorem kf_setIdx (r : Regs w 1021) (k : ℕ) : KF (PerfORAM.EmbedR.setIdx r k) r := by
  unfold PerfORAM.EmbedR.setIdx
  exact kf_trans (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
    (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
theorem kf_zW (r : Regs w 1021) : KF (zW r 990) r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [zW, ldW] <;> rw [if_neg (by decide)]
theorem kf_cpreR (k : ℕ) (r : Regs w 1021) : KF (cpreR k r) r := by
  unfold cpreR CPhase.cpre
  exact kf_trans (kf_setPh _ _) (kf_trans (kf_setIdx _ _) (kf_trans
    (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)) (kf_trans
    (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)) (kf_trans (kf_setLx _ _) (kf_zW _)))))
end kf
section comp
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c' : ℕ)
noncomputable def rB (r : Regs w 1021) : Regs w 1021 :=
  setLv (setLx (setPh (PerfORAM.EmbedR.setIdx (cpreR 14 (spR (setLx (setLx (setPh r 13) 0) 990)))
    (p.cA c').length) 16) 0) 0
noncomputable def mB (vA : OblivCircuit.Circuit.Tape (p.cA c')) (r : Regs w 1021) (m : Mem w) : Mem w :=
  OblivCircuit.Circuit.run (p.cA c') vA (svMem a.sbP (setLx (setPh r 13) 0) m 990)
theorem ievl_pB (vA : OblivCircuit.Circuit.Tape (p.cA c')) (r : Regs w 1021) (m : Mem w) (t : Trace)
    (ds : DS w) (bh : Hist w) (D : Fin a.NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl a.NP a.hNP (pB a p c' vA) (some (r, m, t), ds, bh) D S i =
      ((some (rB p c' r, mB a p c' vA r m,
        t ++ (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c'))), ds, bh), D, [], []) := by
  simp only [pB, List.singleton_append, ievl_up, detU_some, ievl_nil, List.append_nil, List.nil_append,
    List.append_assoc]
  rfl
theorem ievl_pD (vB : OblivCircuit.Circuit.Tape (p.cB c')) (r : Regs w 1021) (m : Mem w) (t : Trace)
    (ds : DS w) (bh : Hist w) (D : Fin a.NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl a.NP a.hNP (pD a p c' vB) (some (r, m, t), ds, bh) D S i =
      ((some (setLx (setPh (PerfORAM.EmbedR.setIdx (cpreR 19 (xlU a p r)) (p.cB c').length) 21) 0,
        OblivCircuit.Circuit.run (p.cB c') vB m,
        t ++ PerfORAM.EmbedR.circTrace (p.cB c')), ds, bh), D, [], []) := by
  simp only [pD, List.singleton_append, ievl_up, detU_some, ievl_nil, List.append_nil, List.nil_append,
    List.append_assoc]
theorem pg_upd (r : Regs w 1021) (i : Fin (1021 + 3)) (v : Word w) (h1 : i ≠ pgLo) (h2 : i ≠ pgHi) :
    pgcnt (Function.update r i v) = pgcnt r := by
  unfold pgcnt; rw [Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]
theorem pg_rB (r : Regs w 1021) : pgcnt (rB p c' r) = gcnt r := by
  simp only [rB, spR, saveG, setLv, setLx, setPh, cpreR, CPhase.cpre, PerfORAM.EmbedR.setIdx, zW, ldW, pgcnt, gcnt]
  simp (config := {decide := true}) only [Function.update_apply, pgLo, pgHi, gLo, gHi, phR, lxR, lvR, cR,
    PerfORAM.EmbedR.iG, PerfORAM.EmbedR.iGh, PerfORAM.EmbedR.iR, PerfORAM.EmbedR.iJ, if_true, if_false, ldW]
theorem kf_rB (r : Regs w 1021) : KF (rB p c' r) r := by
  unfold rB
  exact kf_trans (kf_setLv _ _) (kf_trans (kf_setLx _ _) (kf_trans (kf_setPh _ _) (kf_trans (kf_setIdx _ _)
    (kf_trans (kf_cpreR _ _) (kf_trans (kf_spR _) (kf_trans (kf_setLx _ _) (kf_trans (kf_setLx _ _)
      (kf_setPh _ _))))))))
theorem ph_rB (r : Regs w 1021) (hw : 16 < 2 ^ w) : phOf (rB p c' r) = 16 := by
  unfold rB; rw [ph_setLv]; unfold phOf; rw [ph_setLx]; exact ph_set _ hw
theorem lv_rB (r : Regs w 1021) : lvOf (rB p c' r) = 0 := by
  unfold rB; exact lv_set _ (Nat.two_pow_pos w)
theorem pg_hf {r' r : Regs w 1021} (h : HF r' r) : pgcnt r' = pgcnt r := by
  unfold pgcnt
  rw [h pgLo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h pgHi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
theorem pc_r10U (r : Regs w 1021) : pcOf (r10U r) = 0 := by
  unfold r10U pcOf setMd setPc
  rw [Function.update_of_ne (by decide), Function.update_self]
  simp [Word.ofNat]
theorem ievl_seq (p q : List (PIns (CS w) w)) (s : CS w) (D : Fin a.NP → Word w) (S : ℕ → Trace) (i : ℕ)
    (s1 : CS w) (D1 : Fin a.NP → Word w) (h1 : (ievl a.NP a.hNP p s D S i).1 = s1)
    (h2 : (ievl a.NP a.hNP p s D S i).2.1 = D1) :
    (ievl a.NP a.hNP (p ++ q) s D S i).1 = (ievl a.NP a.hNP q s1 D1 S (i + cntQ p)).1 ∧
      (ievl a.NP a.hNP (p ++ q) s D S i).2.1 = (ievl a.NP a.hNP q s1 D1 S (i + cntQ p)).2.1 := by
  rw [ievl_append_full, h1, h2]; exact ⟨rfl, rfl⟩
theorem ievl_1020 (hL : WRelF.LayL a) (vA : OblivCircuit.Circuit.Tape (p.cA c'))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE c' a.L).V) (vB : OblivCircuit.Circuit.Tape (p.cB c'))
    (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w)
    (D : Fin a.NP → Word w) (mL : Mem w) (S : ℕ → Trace) (i : ℕ) (hD : ∀ k : Fin a.NP, D k = mL k)
    (hok : Ok c' rh) (hw1 : 1 ≤ w)
    (hA : ∀ l < p.nX, p.xa0 + 0 + l < a.NP)
    (hgk : gokT a.SpP (p.CX c') (gcnt (r10U rh)) ((List.range p.nX).map fun l => S (i + l)) = true)
    (hnX : 0 + p.nX < 2 ^ w)
    (xr r3 : ℕ → Regs w 990) (mem3 : ℕ → Mem w) (te : ℕ → Trace)
    (hX : ∀ j (hj : j < a.L) (hx : p.xl c' j = true),
        (∀ q : Fin (990 + 3), 3 ≤ q.val → xr j q = mh (a.csb j + (q.val - 3))) ∧
        Tape.detRun (cExt a p c' j).M O (fE j) (xtN a p O hw fP hlay fE hLw hcCE c' a.L vX j hj hx)
          (setIn (xr j) OblivHT.extractCmd) (view (a.cbase j) (a.cSp j) mh) = some (r3 j, mem3 j, te j) ∧
        (∀ e ∈ te j, e.2 < a.cSp j) ∧ (te j).length ≤ p.cCE j)
    (hfr : ∀ (r : Regs w 1021) j, j < a.L → p.xl c' j = true → ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j →
        mB a p c' vA r (wrX mh mL p.xa0 p.xout 0 p.nX) y = mh y) :
    ∃ (r2 rF : Regs w 1021) (ds' : DS w) (bh' : Hist w),
      StX r2 (r10U rh) ∧
      gcnt r2 ≤ gcnt (r10U rh) + (((List.range p.nX).map fun l => S (i + l)).map List.length).sum ∧
      (ievl a.NP a.hNP (p1020 a p O hw fP hlay fE hLw hcCE c' vA vX vB) (some (rh, mh, t), ds, bh) D S i).1 =
        (some (rF, OblivCircuit.Circuit.run (p.cB c') vB
            (mrgN a p c' (mB a p c' vA r2 (wrX mh mL p.xa0 p.xout 0 p.nX)) mem3 a.L),
          t ++ (trX a.baseP p.xout 0 p.nX i S ++ (svTr a.sbP 990 ++ (PerfORAM.EmbedR.circTrace (p.cA c') ++
            (trN a p c' te a.L ++ PerfORAM.EmbedR.circTrace (p.cB c')))))), ds', bh') ∧
      (∀ k : Fin a.NP,
        (ievl a.NP a.hNP (p1020 a p O hw fP hlay fE hLw hcCE c' vA vX vB) (some (rh, mh, t), ds, bh) D S i).2.1 k =
          mL k) ∧
      cntQ (p1020 a p O hw fP hlay fE hLw hcCE c' vA vX vB) = p.nX ∧
      Z 21 c' rF ∧ KF rF rh ∧ pgcnt rF = gcnt r2 := by
  obtain ⟨r2, ds2, bh2, f1, f2, s2, g2, -, -, c2⟩ := ievl_xl a.NP a.hNP a.baseP a.SpP S (p.CX c') p.xa0 p.xout hw1
    p.nX 0 (r10U rh) mh (t ++ []) ds bh D mL i hD (fun l hl => hA l hl) hgk (pc_r10U rh) hnX
  have eA1 : (ievl a.NP a.hNP (pA a p c') (some (rh, mh, t), ds, bh) D S i).1 =
      (some (r2, wrX mh mL p.xa0 p.xout 0 p.nX, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S), ds2, bh2) := by
    unfold pA; rw [List.singleton_append, ievl_up, detU_some]
    rw [List.range_eq_range']; exact f1
  have eA2 : ∀ k, (ievl a.NP a.hNP (pA a p c') (some (rh, mh, t), ds, bh) D S i).2.1 k = mL k := by
    unfold pA; rw [List.singleton_append, ievl_up, detU_some]
    rw [List.range_eq_range']; exact f2
  have cA0 : cntQ (pA a p c') = p.nX := by
    unfold pA; rw [cntQ_append, List.range_eq_range', c2]; simp [cntQ]
  have hct : ctrOf (rB p c' r2) = c' :=
    (kf_ok (kf_trans (kf_rB p c' r2) (kf_trans (kf_of_stX s2) (kf_r10U rh))) hok).2
  set m0 := mB a p c' vA r2 (wrX mh mL p.xa0 p.xout 0 p.nX) with hm0
  set D1 := (ievl a.NP a.hNP (pA a p c') (some (rh, mh, t), ds, bh) D S i).2.1 with hD1
  obtain ⟨r7, e7, hp7, hl7, hf7⟩ := ievl_dX a p O hw fP hlay fE hLw hcCE c' hL (rB p c' r2) m0
    (t ++ [] ++ trX a.baseP p.xout 0 p.nX i S ++ (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c')))
    ds2 bh2 D1 S xr r3 mem3 te (ph_rB p c' r2 (by omega)) (lv_rB p c' r2) hct a.L le_rfl vX
    (i + cntQ (pA a p c') + cntQ (pB a p c' vA)) (fun j hj hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hX j hj hx
      refine ⟨fun q hq => ?_, ?_, h3, h4⟩
      · have := hL.1 j
        rw [h1 q hq, hm0, hfr r2 j hj hx _ (by omega) (by have := q.isLt; omega)]
      · have e : view (a.cbase j) (a.cSp j) m0 = view (a.cbase j) (a.cSp j) mh := by
          funext y; simp only [view]
          split_ifs with hy
          · have := hL.1 j
            rw [hm0, hfr r2 j hj hx _ (by omega) (by omega)]
          · rfl
        rw [e]; exact h2)
  have q1 := ievl_seq a (pA a p c') (pB a p c' vA ++ ((dXc a p O hw fP hlay fE hLw hcCE c' a.L).prog vX ++ pD a p c' vB))
    _ D S i _ D1 eA1 rfl
  have q2 := ievl_seq a (pB a p c' vA) ((dXc a p O hw fP hlay fE hLw hcCE c' a.L).prog vX ++ pD a p c' vB)
    (some (r2, wrX mh mL p.xa0 p.xout 0 p.nX, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S), ds2, bh2)
    D1 S (i + cntQ (pA a p c'))
    (some (rB p c' r2, m0, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S ++
      (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c'))), ds2, bh2) D1 (by rw [ievl_pB]) (by rw [ievl_pB])
  have q3 := ievl_seq a ((dXc a p O hw fP hlay fE hLw hcCE c' a.L).prog vX) (pD a p c' vB)
    (some (rB p c' r2, m0, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S ++
      (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c'))), ds2, bh2)
    D1 S (i + cntQ (pA a p c') + cntQ (pB a p c' vA))
    (some (r7, mrgN a p c' m0 mem3 a.L, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S ++
      (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c')) ++ trN a p c' te a.L), ds2, bh2) D1
    (by rw [e7]) (by rw [e7])
  have hlen := ievl_len a.NP a.hNP ((dXc a p O hw fP hlay fE hLw hcCE c' a.L).prog vX)
    (some (rB p c' r2, m0, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S ++
      (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c'))), ds2, bh2) D1 S
    (i + cntQ (pA a p c') + cntQ (pB a p c' vA))
  rw [e7] at hlen
  have hxl : xlU a p r7 = setLx (setPh r7 19) 0 := by
    simp only [xlU]; rw [if_neg (by rw [hl7]; omega)]
  have hkf7 : KF r7 rh := kf_trans (kf_of_hf hf7) (kf_trans (kf_rB p c' r2) (kf_trans (kf_of_stX s2) (kf_r10U rh)))
  have hkfF : KF (setLx (setPh (PerfORAM.EmbedR.setIdx (cpreR 19 (xlU a p r7)) (p.cB c').length) 21) 0) r7 := by
    rw [hxl]
    exact kf_trans (kf_setLx _ _) (kf_trans (kf_setPh _ _) (kf_trans (kf_setIdx _ _) (kf_trans (kf_cpreR _ _)
      (kf_trans (kf_setLx _ _) (kf_setPh _ _)))))
  refine ⟨r2, setLx (setPh (PerfORAM.EmbedR.setIdx (cpreR 19 (xlU a p r7)) (p.cB c').length) 21) 0, ds2, bh2,
    s2, g2, ?_, ?_, ?_, ⟨?_, lx_setLx' _, kf_ok (kf_trans hkfF hkf7) hok⟩, kf_trans hkfF hkf7, ?_⟩
  · unfold p1020
    rw [q1.1, q2.1, q3.1, ievl_pD]
    simp only [List.append_nil, List.append_assoc, hm0]
  · intro k
    unfold p1020
    rw [q1.2, q2.2, q3.2, ievl_pD]
    exact eA2 k
  · unfold p1020
    simp only [cntQ_append, cA0]
    have h1 : cntQ (pB a p c' vA) = 0 := by simp [pB, cntQ]
    have h2 : cntQ (pD a p c' vB) = 0 := by simp [pD, cntQ]
    rw [h1, h2, ← hlen]; rfl
  · unfold phOf; rw [ph_setLx]; exact ph_set _ (by omega)
  · rw [← pg_rB p c' r2, ← pg_hf hf7, hxl]
    simp only [setLx, setPh, cpreR, CPhase.cpre, PerfORAM.EmbedR.setIdx, zW, ldW, pgcnt]
    simp (config := {decide := true}) only [Function.update_apply, pgLo, pgHi, phR, lxR, cR,
      PerfORAM.EmbedR.iG, PerfORAM.EmbedR.iGh, PerfORAM.EmbedR.iR, PerfORAM.EmbedR.iJ, if_true, if_false, ldW]
end comp
section trace
theorem sXl_prog (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
    (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) (c : ℕ) (hnX : p.nX < 2 ^ w)
    (hCX : p.CX c < 2 ^ w * 2 ^ w) (hxo : ∀ j < p.nX, Av a (p.xout + j))
    (v : (pfD_sXl a p O hw fP hdis c hnX hCX hxo).V) :
    (pfD_sXl a p O hw fP hdis c hnX hCX hxo).prog v =
      (List.range p.nX).flatMap (itProg a.baseP a.SpP (p.CX c) (qX p.xa0) (gX p.xout)) := by
  unfold pfD_sXl
  exact loop_prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
theorem trX_eq_trXL (a : APar w) (p : RPar w) (L : List Trace) (i : ℕ) :
    trX a.baseP p.xout 0 p.nX i (fun k => L.getD k []) = WRelQ.trXL a p (fun j => L.getD (i + j) []) := by
  simp only [trX, WRelQ.trXL, Nat.add_zero]
theorem flatMap_zip_map {β : Type} (te : ℕ → Trace) (F : ℕ × Trace → List β) :
    ∀ l : List ℕ, (l.zip (l.map te)).flatMap F = l.flatMap fun j => F (j, te j)
  | [] => rfl
  | j :: l => by simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, flatMap_zip_map te F l]
theorem trN_eq_trXC (a : APar w) (p : RPar w) (c' : ℕ) (te : ℕ → Trace) :
    trN a p c' te a.L = WRelQ.trXC a p c' ((WRelQ.xlv a p c').map te) := by
  unfold trN WRelQ.trXC WRelQ.xlv
  rw [flatMap_zip_map]
end trace
section split
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB fE : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (c' : ℕ) (H : RHyp a p c') (HL : RLay a p c')
theorem rbS_prog_1020 (v : (pfD_rbS a p O fP fB fE hdis hlay c' H HL).V) :
    (pfD_rbS a p O fP fB fE hdis hlay c' H HL).prog v =
      p1020 a p O H.hw fP hlay fE H.hLw H.hcCE c' v.2.2.2.2.1 v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sBld a p O H.hw fP fB c' H.hcCB HL.tj).prog v.2.2.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sCC a p O H.hw fP c' H.hC HL.gC).prog v.2.2.2.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sCCe a p O H.hw fP c').prog v.2.2.2.2.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sZP a p O H.hw fP c' hdis).prog v.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ++
      ((pfD_sBl a p O H.hw fP hdis c' H.hnB H.hCB HL.sr).prog v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ++
      (pfD_sBe a p O H.hw fP c').prog v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))) := by
  rw [WRelR2.rbS_prog, sEntR_prog, sXl_prog, sXe_prog, sSpR_prog, sCA_prog, sCAe_prog, sXEnd_prog, sCB_prog,
    sCBe_prog]
  simp only [p1020, pA, pB, pD, List.append_assoc]
end split
section frame
theorem mrgN_out (a : APar w) (p : RPar w) (c' : ℕ) (m0 : Mem w) (mem3 : ℕ → Mem w) (y : ℕ) :
    ∀ k, (∀ j < k, p.xl c' j = true → y < a.cbase j ∨ a.cbase j + a.cSp j ≤ y) → mrgN a p c' m0 mem3 k y = m0 y
  | 0, _ => rfl
  | k + 1, h => by
    have ih := mrgN_out a p c' m0 mem3 y k (fun j hj hx => h j (by omega) hx)
    simp only [mrgN]
    split_ifs with hx
    · simp only [merge]
      rw [if_neg (by have := h k (by omega) hx; omega)]; exact ih
    · exact ih
theorem svMem_out (sb : ℕ) (r : Regs w 1021) (m : Mem w) (y : ℕ) (h : y < sb ∨ sb + 990 ≤ y) :
    svMem sb r m 990 y = m y := by
  simp only [svMem]; rw [if_neg (by omega)]
theorem wrX_out (m mL : Mem w) (xa0 xout k y : ℕ) (h : y < xout ∨ xout + k ≤ y) :
    wrX m mL xa0 xout 0 k y = m y := by
  simp only [wrX]; rw [if_neg (by omega)]
end frame
theorem gcnt_r10U (r : Regs w 1021) : gcnt (r10U r) = gcnt r := by
  simp only [r10U, setMd, setPc, setLx, setPh, gcnt]
  simp (config := {decide := true}) only [Function.update_apply, gLo, gHi, phR, lxR, pcR, mdR, cR, if_false]
section land
open Headline.WRelGM Headline.WRelR3 Headline.WMark Headline.Contr Headline.DView Headline.WSched Headline.WOram Headline.HSched Headline.WSeg OblivCircuit
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon a p m₁ m₂) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
theorem goodM_of (c : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (u : mU ((c + 1) / b.P0)) (vA : Circuit.Tape (p.cA (c + 1)))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE (c + 1) a.L).V) (vB : Circuit.Tape (p.cB (c + 1)))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodR a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue ω x)
    (hL : WRelF.LayL a)
    (hxe : ∀ j, xe j = p.xl (c + 1) j)
    (hxf : ∀ j < a.L, p.xl (c + 1) j = true → a.full c j = true)
    (hbt : ∀ j j', j < a.L → j' < a.L → a.full c j = true → a.full c j' = true →
      bt b.KL (c / b.P0) j = bt b.KL (c / b.P0) j' → j = j')
    (hMe : ∀ j < a.L, p.xl (c + 1) j = true → M (bt b.KL (c / b.P0) j) = (cExt a p (c + 1) j).M)
    (hfue : ∀ j < a.L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j)
    (hvX : ∀ j (hj : j < a.L) (hx : p.xl (c + 1) j = true),
      xtN a p O hw fP hlay fE hLw hcCE (c + 1) a.L vX j hj hx =
        WRelF.tc (hMe j hj hx) (hfue j hj hx) (ue (bt b.KL (c / b.P0) j)))
    (hgE : ∀ j < a.L, p.xl (c + 1) j = true →
      (∀ e ∈ ω.r.pend (bt b.KL (c / b.P0) j), e.2 < a.cSp j) ∧
        (ω.r.pend (bt b.KL (c / b.P0) j)).length ≤ p.cCE j)
    (hA : ∀ l < p.nX, p.xa0 + 0 + l < a.NP) (hnX : p.nX < 2 ^ w)
    (hgk : gokT a.SpP (p.CX (c + 1)) (sumLen b.L (b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c)))
      ((List.range p.nX).map fun l => b.L.getD (b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + l) []) = true)
    (hnA : Pb.nA c = p.nX) (htrA : Pb.trA c = WRelQ.trAg a p c)
    (hsrc : Pb.srcs c = (WRelQ.xlv a p (c + 1)).map fun j => bt b.KL (c / b.P0) j)
    (hfX : ∀ j < a.L, p.xl (c + 1) j = true → ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < a.sbP ∨ a.sbP + 990 ≤ y) ∧
      ∀ (t : Circuit.Tape (p.cA (c + 1))) (m : Mem w), Circuit.run (p.cA (c + 1)) t m y = m y)
    (hfS : ∀ j < a.L, a.full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) →
      ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < a.sbP ∨ a.sbP + 990 ≤ y) ∧
      (∀ (t : Circuit.Tape (p.cA (c + 1))) (m : Mem w), Circuit.run (p.cA (c + 1)) t m y = m y) ∧
      (∀ (t : Circuit.Tape (p.cB (c + 1))) (m : Mem w), Circuit.run (p.cB (c + 1)) t m y = m y))
    (hImg : ∀ (mL : Mem w) (V : List (Ent w)) (rr : Regs w 1021) (m : Mem w),
      Rep mL b.lv (b.cDf c + 1) b.bB (b.nEf c) (V ++ arr mL b.bB (b.nEf c)) → (∀ e ∈ V, tagSt (e 1) = 0) →
      arr (svMem a.sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990) (p.xout + R.xB) (R.nEo (c + 1)) =
          arr mL b.bB (b.nEf c) ∧
        ∀ k, (vImg a p R (c + 1) (svMem a.sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990)).find? (fk k) =
          (V ++ arr mL b.bB (b.nEf c)).find? (fk k))
    (hD2 : ∀ (m : Mem w) (mem3 : ℕ → Mem w),
      arr (Circuit.run (p.cB (c + 1)) vB (mrgN a p (c + 1) m mem3 a.L)) R.d2 (R.n2 (c + 1)) =
        arr m R.d2 (R.n2 (c + 1)))
    (hMrg : ∀ rh' mh' t' ds' bh', (cstep a.NP a.hNP (fun k => b.L.getD k [])
        ((p1020 a p O hw fP hlay fE hLw hcCE (c + 1) vA vX vB).map liftH) x).1.2 =
          (some (rh', mh', t'), ds', bh') →
      MrgM a p Pb b A n M fu Tl Sim κ mU mν mG c u { ω with r := WOL.stC Pb c ω.r } mh') :
    GoodM a p R Pb b O A n M fu Tl Sim κ mU mν mG c u { ω with r := WOL.stC Pb c ω.r }
      (cstep a.NP a.hNP (fun k => b.L.getD k [])
        ((p1020 a p O hw fP hlay fE hLw hcCE (c + 1) vA vX vB).map liftH) x) := by
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; norm_num at hw)
  obtain ⟨xs, hRc, hRec, -⟩ := hG
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, -, hok, hi, hip, hLL, hpg, ht, han, hDV, hS, hlg, -, hVL⟩ := hRc
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk⟩ := hDV
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hDm
  subst hx
  set E := EL a b c a.L xe with hE
  have hEj : ∀ j < a.L, p.xl (c + 1) j = true → E (bt b.KL (c / b.P0) j) := fun j hj hx =>
    ⟨j, hj, hxf j hj hx, by rw [hxe]; exact hx, rfl⟩
  have hex : ∀ j, ∃ (r3 : Regs w 990) (mem3 : Mem w), j < a.L → p.xl (c + 1) j = true →
      Tape.detRun (M (bt b.KL (c / b.P0) j)) O (fu (bt b.KL (c / b.P0) j)) (ue (bt b.KL (c / b.P0) j))
        (setIn (xs (bt b.KL (c / b.P0) j)).r OblivHT.extractCmd) (xs (bt b.KL (c / b.P0) j)).mem =
          some (r3, mem3, ω.r.pend (bt b.KL (c / b.P0) j)) := by
    intro j
    by_cases h : j < a.L ∧ p.xl (c + 1) j = true
    · obtain ⟨⟨-, -, r3, mem3, te, hd, -, hpe⟩, -⟩ := hRec j h.1 (hxf j h.1 h.2) (by rw [hxe]; exact h.2)
      exact ⟨r3, mem3, fun _ _ => by rw [hpe]; exact hd⟩
    · exact ⟨fun _ => OblivRAM.Word.zero w, fun _ => OblivRAM.Word.zero w, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose r3 mem3 hd3 using hex
  have hSl : ∀ j (hj : j < a.L) (hx : p.xl (c + 1) j = true),
      (∀ q : Fin (990 + 3), 3 ≤ q.val → (xs (bt b.KL (c / b.P0) j)).r q = mh (a.csb j + (q.val - 3))) ∧
      (xs (bt b.KL (c / b.P0) j)).mem = view (a.cbase j) (a.cSp j) mh := by
    intro j hj hx
    obtain ⟨-, hsg⟩ := hRec j hj (hxf j hj hx) (by rw [hxe]; exact hx)
    obtain ⟨x0, hsl, hxr, hxm, -, -⟩ := hsg rh mh t ds bh rfl
    rw [rst_sl_in E xs ω (hEj j hj hx)] at hsl
    cases hsl
    exact ⟨hxr, hxm⟩
  obtain ⟨r2, rF, ds', bh', s2, g2, e1, e2, e3, hZ, hKF, hpgF⟩ :=
    ievl_1020 a p O hw fP hlay fE hLw hcCE (c + 1) hL vA vX vB rh mh t ds bh D mL (fun k => b.L.getD k []) i
      hDm hok hw1 hA
      (gokT_mono _ _ _ (gcnt (r10U rh)) (sumLen b.L i) (by rw [gcnt_r10U]; exact hpg) (by
        rw [show i = b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) from hi.trans hip]; exact hgk))
      (by omega) (fun j => (xs (bt b.KL (c / b.P0) j)).r) r3 mem3 (fun j => ω.r.pend (bt b.KL (c / b.P0) j))
      (fun j hj hx => by
        obtain ⟨h1, h2⟩ := hSl j hj hx
        refine ⟨h1, ?_, (hgE j hj hx).1, (hgE j hj hx).2⟩
        rw [hvX j hj hx, ← WRelF.detRun_tc O (hMe j hj hx) (hfue j hj hx), ← h2]
        exact hd3 j hj hx)
      (fun r j hj hx y h1 h2 => by
        obtain ⟨hx1, hs1, hc1⟩ := hfX j hj hx y h1 h2
        simp only [mB]
        rw [hc1, svMem_out _ _ _ _ hs1, wrX_out _ _ _ _ _ _ hx1])
  set P1 := p1020 a p O hw fP hlay fE hLw hcCE (c + 1) vA vX vB with hP1
  have ecs : cstep a.NP a.hNP (fun k => b.L.getD k []) (P1.map liftH) ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0, (ievl a.NP a.hNP P1 (some (rh, mh, t), ds, bh) D (fun k => b.L.getD k []) i).1),
        (ievl a.NP a.hNP P1 (some (rh, mh, t), ds, bh) D (fun k => b.L.getD k []) i).2.1, i + cntQ P1) := by
    simp only [cstep, ievl_liftH, cntQ_liftH]
  have hMrg' := hMrg
  rw [ecs, e1] at hMrg'
  rw [ecs, e1, e3]
  set mx := svMem a.sbP (setLx (setPh r2 13) 0) (wrX mh mL p.xa0 p.xout 0 p.nX) 990 with hmx
  set mF := Circuit.run (p.cB (c + 1)) vB (mrgN a p (c + 1) (mB a p (c + 1) vA r2 (wrX mh mL p.xa0 p.xout 0 p.nX))
    mem3 a.L) with hmF
  have hip' : ω.r.ip = b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) := hip
  have hi' : i = ω.r.ip := hi
  have hfrS : ∀ j < a.L, a.full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) →
      ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j → mF y = mh y := by
    intro j hj hf hxl htj y h1 h2
    obtain ⟨hx1, hs1, hcA, hcB⟩ := hfS j hj hf hxl htj y h1 h2
    rw [hmF, hcB, mrgN_out a p (c + 1) _ mem3 y a.L (fun j' hj' hx' => by
      have hne : j ≠ j' := by rintro rfl; rw [hxl] at hx'; exact Bool.false_ne_true hx'
      have := hL.2 j j' hne y h1 h2
      have := hL.1 j'
      omega)]
    simp only [mB]
    rw [hcA, svMem_out _ _ _ _ hs1, wrX_out _ _ _ _ _ _ hx1]
  refine ⟨rF, mF, t ++ (trX a.baseP p.xout 0 p.nX i (fun k => b.L.getD k []) ++ (svTr a.sbP 990 ++
      (PerfORAM.EmbedR.circTrace (p.cA (c + 1)) ++ (trN a p (c + 1) (fun j => ω.r.pend (bt b.KL (c / b.P0) j)) a.L ++
        PerfORAM.EmbedR.circTrace (p.cB (c + 1)))))), ds', bh', rfl, hh, hcc, hZ, ?_, ?_, hLL, ?_, ?_, ?_, ?_,
    hMrg' _ _ _ _ _ rfl, ?_, hlg, hVL⟩
  · show i + p.nX = ω.r.ip + Pb.nA c
    rw [hnA, hi']
  · show ω.r.ip + Pb.nA c = _
    rw [hip']
  · show pgcnt rF ≤ sumLen b.L (i + p.nX)
    rw [hpgF, sumLen_add]
    rw [gcnt_r10U] at g2
    have := g2
    omega
  · show _ = ω.r.tr ++ Pb.trA c (fun j => ω.r.L.getD (ω.r.ip + j) []) ((Pb.srcs c).map ω.r.pend)
    have hLL' : ω.r.L = b.L := hLL
    have ht' : t = ω.r.tr := ht
    rw [htrA, hsrc, List.map_map, hLL', ← hi', ← ht', trX_eq_trXL, trN_eq_trXC]
    rfl
  · show rF anR = ω.r.an
    rw [hKF.2.2.2]; exact han
  · refine ⟨mL, σ, St, e2, hRep, hVf, hBok, fun j hj hf x0 hx0 => ?_, hMk, mx, vA,
      (hImg mL ω.r.V _ _ hRep hVf).1, (hImg mL ω.r.V _ _ hRep hVf).2, hD2 _ mem3⟩
    by_cases hEX : E (bt b.KL (c / b.P0) j)
    · exfalso
      obtain ⟨j', hj', hf', hxe', hb'⟩ := hEX
      obtain ⟨⟨hemp, -⟩, -⟩ := hRec j' hj' hf' hxe'
      have : ω.sl (bt b.KL (c / b.P0) j) = .real x0 := hx0
      rw [← hb', hemp] at this
      cases this
    · exact hSt j hj hf x0 (by rw [rst_sl_of E xs ω hEX]; exact hx0)
  · intro j hj hf hxl htj hT
    obtain ⟨x0, hsl, hxr, hxm, hre, hbx⟩ := hS j hj hf hT
    have hEX : ¬ E (bt b.KL (c / b.P0) j) := by
      rintro ⟨j', hj', hf', hxe', hb'⟩
      have := hbt j' j hj' hj hf' hf hb'
      subst this
      rw [hxe, hxl] at hxe'; exact Bool.false_ne_true hxe'
    rw [rst_sl_of E xs ω hEX] at hsl
    refine ⟨x0, hsl, fun k hk => ?_, ?_, hre, hbx⟩
    · rw [hxr k hk, hfrS j hj hf hxl htj _ (by omega) (by have := hL.1 j; have := k.isLt; omega)]
    · rw [hxm]; funext y; simp only [view]
      split_ifs with hy
      · have := hL.1 j
        rw [hfrS j hj hf hxl htj _ (by omega) (by omega)]
      · rfl
end land
end Headline.WRelR6
end
section
set_option autoImplicit false
namespace Headline.WRelR7
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5
variable {w : ℕ}
section shape
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ) (fB : ℕ → ℕ) (c : ℕ)
def preB : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace := fun r m => (bnx (setLx (zW r 990) 990), m, [])
def postB (c : ℕ) : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace := fun r m =>
  (setLx (setPh (setLx r 990) 24) 0, svMem (a.csb (p.tj c)) r m 990, svTr (a.csb (p.tj c)) 990)
theorem rd_bnx (r : Regs w 1021) :
    rd hC9 (bnx (setLx (zW r 990) 990)) = setIn (fun _ => Word.zero w) OblivHT.buildCmd := by
  simp only [bnx]
  rw [rd_setG hC9 (le_refl 990), rd_setPh', rd_setIn', rd_setLx]
  funext i
  simp only [setIn]
  split_ifs with hi
  · rfl
  · simp only [rd, zW, ldW, Fin.val_castLE]
    rw [if_pos ⟨by omega, by have := i.isLt; omega⟩]
theorem gcnt_bnx (r : Regs w 1021) : gcnt (bnx r) = 0 := by
  simp only [bnx]; exact gcnt_setG _ 0 (by positivity)
def regB (c : ℕ) (r : Regs w 1021) (ri : Regs w 990) (k : ℕ) : Regs w 1021 :=
  setLx (setPh (setLx (gpost (cBld a p c) (bnx (setLx (zW r 990) 990)) ri k) 990) 24) 0
theorem regB_hi (r : Regs w 1021) (ri : Regs w 990) (k : ℕ) (i : Fin (1021 + 3)) (h : 998 ≤ i.val)
    (h2 : i ≠ gLo) (h3 : i ≠ gHi) : regB a p c r ri k i = r i := by
  have hp : i ≠ phR := fun e => by rw [e] at h; simp [phR, cR] at h
  have hl : i ≠ lxR := fun e => by rw [e] at h; simp [lxR, cR] at h
  simp only [regB, gpost, cBld, bnx, setLx, setPh, setG]
  rw [Function.update_of_ne hl, Function.update_of_ne hp, Function.update_of_ne hl,
    Function.update_of_ne hl, Function.update_of_ne hp, Function.update_of_ne h3, Function.update_of_ne h2]
  simp only [CombX.Wrap.ext]
  rw [dif_neg (by omega), Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne hp]
  simp only [setIn]
  rw [dif_neg (by omega), Function.update_of_ne hl]
  simp only [zW, ldW]
  rw [if_neg (by omega)]
theorem gpostB_in (r : Regs w 1021) (ri : Regs w 990) (k : ℕ) (j : Fin (990 + 3)) (hj : 3 ≤ j.val) :
    gpost (cBld a p c) (bnx (setLx (zW r 990) 990)) ri k (wI (j.val - 3)) = ri j := by
  have hw' : (wI (j.val - 3)).val = j.val := by rw [wI_val (by have := j.isLt; omega)]; omega
  have hjl := j.isLt
  simp only [gpost, cBld, setLx, setPh, setG]
  rw [Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [lxR, cR] at e; omega),
    Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [phR, cR] at e; omega),
    Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [gHi, cR] at e; omega),
    Function.update_of_ne (fun e => by rw [Fin.ext_iff, hw'] at e; simp [gLo, cR] at e; omega)]
  simp only [CombX.Wrap.ext]
  rw [dif_pos (by rw [hw']; omega)]
  congr 1; exact Fin.ext hw'
end shape
section bld
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon a p m₁ m₂) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
def BldOver (X Sp C : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) : Prop :=
  ∃ x, ω.sl X = .real x ∧ WReach.Reach (WPW Pb A n M fu Tl Sim κ mU mν mG) O X x ∧
    ¬ ((∀ e ∈ x.tb, e.2 < Sp) ∧ x.tb.length ≤ C)
def TgtG (c : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (mh : Mem w) : Prop :=
  ∃ x, ω.sl ((c + 1) / b.P0) = .real x ∧
    (∀ k : Fin (990 + 3), 3 ≤ k.val → x.r k = mh (a.csb (p.tj (c + 1)) + (k.val - 3))) ∧
    x.mem = view (a.cbase (p.tj (c + 1))) (a.cSp (p.tj (c + 1))) mh ∧
    WReach.Reach (WPW Pb A n M fu Tl Sim κ mU mν mG) O ((c + 1) / b.P0) x ∧
    badX (ω.gl ((c + 1) / b.P0)) x.S₁ x.S₂ = false ∧ x.h = [] ∧ ω.gl ((c + 1) / b.P0) = [] ∧
    (∀ e ∈ x.tb, e.2 < a.cSp (p.tj (c + 1))) ∧ x.tb.length ≤ p.cCB (p.tj (c + 1)) ∧
    x.S₁ = OblivHT2.readArrAt (3 * n ((c + 1) / b.P0)) m₁ x.mem ∧
    x.S₂ = OblivHT2.readArrAt (3 * n ((c + 1) / b.P0) + 3 * m₁) m₂ x.mem
def GoodP (c : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) : Prop :=
  ∃ (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w),
    x.1.2 = (some (rh, mh, t), ds, bh) ∧
    x.1.1 = ω.r.h ∧ ω.r.c = c + 1 ∧ Z 24 (c + 1) rh ∧
    x.2.2 = ω.r.ip ∧ ω.r.ip = b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + Pb.nA c ∧ ω.r.L = b.L ∧
    pgcnt rh ≤ sumLen b.L x.2.2 ∧ t = ω.r.tr ∧ rh anR = ω.r.an ∧
    DM a p R Pb b A n M fu Tl Sim κ mU mν mG c ω x.2.1 mh ∧
    TgtG a p Pb b O A n M fu Tl Sim κ mU mν mG c ω mh ∧
    (∀ j < a.L, a.full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) → c + 1 < b.T →
      SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j ω mh) ∧
    (∀ q ∈ ω.r.lg, q.1 ≤ c) ∧ VLog b.P0 c ω.r
theorem DM_congr (c : ℕ) (ω ω' : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (D : Fin a.NP → Word w) (mh mh' : Mem w)
    (hV : ω'.r.V = ω.r.V) (hlg : ω'.r.lg = ω.r.lg)
    (hsl : ∀ j < a.L, a.full c j = true → ω'.sl (bt b.KL (c / b.P0) j) = ω.sl (bt b.KL (c / b.P0) j))
    (hd2 : arr mh' R.d2 (R.n2 (c + 1)) = arr mh R.d2 (R.n2 (c + 1)))
    (h : DM a p R Pb b A n M fu Tl Sim κ mU mν mG c ω D mh) : DM a p R Pb b A n M fu Tl Sim κ mU mν mG c ω' D mh' := by
  obtain ⟨mL, σ, St, h1, h2, h3, h4, h5, h6, mx, tA, h7, h8, h9⟩ := h
  refine ⟨mL, σ, St, h1, by rw [hV]; exact h2, by rw [hV]; exact h3, h4, fun j hj hf x hx => h5 j hj hf x
    (by rw [← hsl j hj hf]; exact hx), fun j hj hf => by rw [hlg]; exact h6 j hj hf, mx, tA, h7,
    by rw [hV]; exact h8, by rw [hd2]; exact h9⟩
theorem arr_congr (m m' : Mem w) (base len : ℕ) (h : ∀ y, base ≤ y → y < base + 3 * len → m' y = m y) :
    arr m' base len = arr m base len := by
  unfold arr
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  funext k
  simp only [entAt]
  exact h _ (by omega) (by have := k.isLt; omega)
theorem gIn_of {k : ℕ} (x : Fin k → OblivHT.Elem w) (h : badIn x = false) : gIn x = x := by
  unfold gIn
  unfold badIn at h
  simp only [Bool.not_eq_false', decide_eq_true_eq] at h
  rw [if_pos h]
theorem bld_rel (c : ℕ) (fB : ℕ → ℕ) (H : HypB a p R Pb b c)
    (hM : M ((c + 1) / b.P0) = (cBld a p (c + 1)).M) (hfu : fu ((c + 1) / b.P0) = fB (p.tj (c + 1)))
    (u : mU ((c + 1) / b.P0)) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodM a p R Pb b O A n M fu Tl Sim κ mU mν mG c u ω x)
    (ub : List Trace × (Fin (fu ((c + 1) / b.P0)) → Tape.Coin (M ((c + 1) / b.P0)))) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG)
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.bld ((c + 1) / b.P0))
          (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.mrg ((c + 1) / b.P0)) ω u) ub) ∨
      BadXI (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0)
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.bld ((c + 1) / b.P0))
          (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.mrg ((c + 1) / b.P0)) ω u) ub) ∨
      BldOver Pb O A n M fu Tl Sim κ mU mν mG ((c + 1) / b.P0) (a.cSp (p.tj (c + 1))) (p.cCB (p.tj (c + 1)))
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.bld ((c + 1) / b.P0))
          (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.mrg ((c + 1) / b.P0)) ω u) ub) ∨
      GoodP a p R Pb b O A n M fu Tl Sim κ mU mν mG c
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.bld ((c + 1) / b.P0))
          (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.mrg ((c + 1) / b.P0)) ω u) ub)
        (cstep a.NP a.hNP (fun k => b.L.getD k [])
          ([PIns.up (pcU O (cBld a p (c + 1)) (fB (p.tj (c + 1))) preB (postB a p (c + 1))
            (tc hM hfu ub.2))].map liftH) x) := by
  have hX0 : ¬ ((c + 1) / b.P0) ≤ 0 := by have := H.X0; omega
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hZ, hi, hip, hLL, hpg, ht, han, hDM, hMrg, hS, hlg, hVL⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hDM
  subst hx
  have em : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.mrg ((c + 1) / b.P0)) ω u =
      setInp (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0) ω (mG ((c + 1) / b.P0) ω.r ω.out u) := rfl
  rw [em]
  set aM := mG ((c + 1) / b.P0) ω.r ω.out u with haM
  by_cases hbad : badIn aM = true
  · left; right
    simp only [evg, if_neg hX0]
    split <;> simp [kill, bldR, setInp] <;> exact Or.inr hbad
  have hbad' : badIn aM = false := by simpa using hbad
  have hview : view (a.cbase (p.tj (c + 1))) (a.cSp (p.tj (c + 1))) mh = OblivHT.loadArr aM := by
    rcases hMrg with h | h
    · exact absurd h hbad
    · exact h
  have hinp : rsA ((WPW Pb A n M fu Tl Sim κ mU mν mG).n ((c + 1) / b.P0))
      ((setInp (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0) ω aM).inp ((c + 1) / b.P0)) = aM := by
    simp only [setInp, Function.update_self, rsA_extA]
    exact gIn_of aM hbad'
  rcases hd : Tape.detRun ((WPW Pb A n M fu Tl Sim κ mU mν mG).M ((c + 1) / b.P0)) O ((WPW Pb A n M fu Tl Sim κ mU mν mG).fu ((c + 1) / b.P0)) ub.2
      (setIn (fun _ => Word.zero w) OblivHT.buildCmd) (OblivHT.loadArr aM) with _ | ⟨r1, mem1, tb⟩
  · left; left
    have ew : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.bld ((c + 1) / b.P0))
        (setInp (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0) ω aM) ub =
        kill (WPW Pb A n M fu Tl Sim κ mU mν mG) (setInp (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0) ω aM) := by
      simp only [evg, if_neg hX0, hinp]; erw [hd]
    rw [ew]; rfl
  have ew : evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.bld ((c + 1) / b.P0))
      (setInp (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0) ω aM) ub =
      bldR (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0) (setInp (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0) ω aM) r1 mem1 tb := by
    simp only [evg, if_neg hX0, hinp]; erw [hd]
  rw [ew]
  have hsup : some (r1, mem1, tb) ∈ (((WPW Pb A n M fu Tl Sim κ mU mν mG).M ((c + 1) / b.P0)).run O
      ((WPW Pb A n M fu Tl Sim κ mU mν mG).fu ((c + 1) / b.P0))
      (setIn (fun _ => Word.zero w) OblivHT.buildCmd) (OblivHT.loadArr aM)).support := by
    rw [Tape.run_tape]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨ub.2, PMF.mem_support_uniformOfFintype _, hd⟩
  have hre := WReach.reach_bld (WPW Pb A n M fu Tl Sim κ mU mν mG) O ((c + 1) / b.P0) aM r1 mem1 tb hsup
  have hsl : (bldR (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0)
      (setInp (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0) ω aM) r1 mem1 tb).sl ((c + 1) / b.P0) =
      .real ⟨tb, OblivHT2.readArrAt (3 * n ((c + 1) / b.P0)) m₁ mem1,
        OblivHT2.readArrAt (3 * n ((c + 1) / b.P0) + 3 * m₁) m₂ mem1, r1, mem1, []⟩ := by
    simp only [bldR, Function.update_self]; rfl
  have hgl : (bldR (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0)
      (setInp (WPW Pb A n M fu Tl Sim κ mU mν mG) ((c + 1) / b.P0) ω aM) r1 mem1 tb).gl ((c + 1) / b.P0) = [] := by
    simp only [bldR, Function.update_self]
  by_cases hgd : (∀ e ∈ tb, e.2 < a.cSp (p.tj (c + 1))) ∧ tb.length ≤ p.cCB (p.tj (c + 1))
  swap
  · right; right; left
    exact ⟨_, hsl, hre, hgd⟩
  by_cases hbx : badX ([] : List (Option (Word w))) (OblivHT2.readArrAt (3 * n ((c + 1) / b.P0)) m₁ mem1)
      (OblivHT2.readArrAt (3 * n ((c + 1) / b.P0) + 3 * m₁) m₂ mem1) = true
  · right; left
    exact Or.inr ⟨_, hsl, by rw [hgl]; exact hbx⟩
  have hbx' : badX ([] : List (Option (Word w))) (OblivHT2.readArrAt (3 * n ((c + 1) / b.P0)) m₁ mem1)
      (OblivHT2.readArrAt (3 * n ((c + 1) / b.P0) + 3 * m₁) m₂ mem1) = false := by simpa using hbx
  right; right; right
  have hdc : Tape.detRun (cBld a p (c + 1)).M O (fB (p.tj (c + 1))) (tc hM hfu ub.2)
      (rd hC9 (preB rh mh).1) (view (cBld a p (c + 1)).base (cBld a p (c + 1)).Sp (preB rh mh).2.1) =
      some (r1, mem1, tb) := by
    show Tape.detRun _ O _ _ (rd hC9 (bnx (setLx (zW rh 990) 990))) (view (a.cbase (p.tj (c + 1))) (a.cSp (p.tj (c + 1))) mh) = _
    rw [rd_bnx, hview, ← detRun_tc O hM hfu]; exact hd
  have hg2 : gcnt (preB rh mh).1 + tb.length ≤ (cBld a p (c + 1)).C := by
    show gcnt (bnx (setLx (zW rh 990) 990)) + tb.length ≤ p.cCB (p.tj (c + 1))
    rw [gcnt_bnx, Nat.zero_add]; exact hgd.2
  have epc := pcD_some O (cBld a p (c + 1)) (fB (p.tj (c + 1))) preB (postB a p (c + 1)) (tc hM hfu ub.2)
    rh mh r1 mem1 tb hdc hgd.1 hg2
  set mN := svMem (a.csb (p.tj (c + 1))) (gpost (cBld a p (c + 1)) (bnx (setLx (zW rh 990) 990)) r1 tb.length)
    (merge (a.cbase (p.tj (c + 1))) (a.cSp (p.tj (c + 1))) mh mem1) 990 with hmN
  have ecs : cstep a.NP a.hNP (fun k => b.L.getD k [])
      ([PIns.up (pcU O (cBld a p (c + 1)) (fB (p.tj (c + 1))) preB (postB a p (c + 1))
        (tc hM hfu ub.2))].map liftH) ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0, (some (regB a p (c + 1) rh r1 tb.length, mN,
        t ++ ([] ++ (relT (a.cbase (p.tj (c + 1))) tb ++ svTr (a.csb (p.tj (c + 1))) 990))), ds, bh)), D, i) := by
    simp only [List.map_cons, List.map_nil, liftH, cstep_up, cstep_nil]
    simp only [pcU, Option.bind_some, epc, Option.map_some]
    simp only [postB, preB, regB, cBld, hmN]
  rw [ecs]
  have hlay1 := H.lay.1 (p.tj (c + 1))
  have hfr : ∀ y, (y < a.csb (p.tj (c + 1)) ∨ a.cbase (p.tj (c + 1)) + a.cSp (p.tj (c + 1)) ≤ y) → mN y = mh y := by
    intro y hy
    rw [hmN, svMem_out _ _ _ _ (by omega)]
    simp only [merge]; rw [if_neg (by omega)]
  refine ⟨regB a p (c + 1) rh r1 tb.length, mN, _, ds, bh, rfl, hh, hcc,
    z_of (by have := H.hw; omega) _ (bld_post a p H.hw (c + 1) rh hZ r1 tb.length 990).2, hi, hip, hLL,
    ?_, ?_, ?_, ?_, ?_, ?_, hlg, hVL⟩
  · unfold pgcnt
    rw [regB_hi a p (c + 1) rh r1 tb.length pgHi (by decide) (by decide) (by decide),
      regB_hi a p (c + 1) rh r1 tb.length pgLo (by decide) (by decide) (by decide)]
    exact hpg
  · show _ = ω.r.tr ++ (Pb.bpre ((c + 1) / b.P0) ++ (relT (Pb.cbase (Pb.lvl ((c + 1) / b.P0))) tb ++
      Pb.bpost ((c + 1) / b.P0)))
    rw [H.bpre, H.bpost, H.cbase, ht]
  · rw [regB_hi a p (c + 1) rh r1 tb.length anR (by decide) (by decide) (by decide)]; exact han
  · refine DM_congr a p R Pb b A n M fu Tl Sim κ mU mν mG c ω _ D mh mN rfl rfl (fun j hj hf => ?_)
      (arr_congr _ _ _ _ fun y h1 h2 => hfr y (H.d2 y h1 h2)) hDM
    simp only [bldR, setInp]
    rw [Function.update_of_ne (H.hne j hj hf)]
  · refine ⟨_, hsl, fun k hk => ?_, ?_, hre, by rw [hgl]; exact hbx', rfl, hgl, hgd.1, hgd.2, rfl, rfl⟩
    · have hk2 := k.isLt
      show r1 k = mN (a.csb (p.tj (c + 1)) + (k.val - 3))
      rw [hmN]
      simp only [svMem]
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, gpostB_in a p (c + 1) rh r1 tb.length k hk]
    · show mem1 = view (a.cbase (p.tj (c + 1))) (a.cSp (p.tj (c + 1))) mN
      funext y
      simp only [view]
      split_ifs with hy
      · rw [hmN, svMem_out _ _ _ _ (by omega)]
        simp only [merge]
        rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
      · rw [detRun_mem _ O _ _ _ _ r1 mem1 tb hd y (fun e he => by have := hgd.1 e he; omega), ← hview]
        simp only [view]; rw [if_neg hy]
  · intro j hj hf hxl hjt hcT
    have hne := H.hne j hj hf
    obtain ⟨y, h1, h2, h3, h4, h5⟩ := hS j hj hf hxl hjt hcT
    have hl2 := H.lay.2 j (p.tj (c + 1)) hjt
    have hlj := H.lay.1 j
    refine ⟨y, by simp only [bldR, setInp, Function.update_of_ne hne]; exact h1, fun k hk => ?_, ?_, ?_,
      by simp only [bldR, setInp, Function.update_of_ne hne]; exact h5⟩
    · rw [h2 k hk]
      exact (hfr _ (hl2 _ (by omega) (by have := k.isLt; omega))).symm
    · rw [h3]; funext z; simp only [view]; split_ifs with hz
      · exact (hfr _ (hl2 _ (by omega) (by omega))).symm
      · rfl
    · exact h4
end bld
section bl
variable (NP : ℕ) (hNP : 0 < NP) (bP SpP : ℕ)
theorem ievl_itBs (S : ℕ → Trace) (C bB src j : ℕ) (hw : 1 ≤ w) (r : Regs w 1021) (m : Mem w) (t : Trace)
    (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (mL : Mem w) (i : ℕ) (hD : ∀ k : Fin NP, D k = mL k)
    (hA : bB + j < NP) (hg1 : ∀ e ∈ S i, e.2 < SpP) (hg2 : gcnt r + (S i).length ≤ C)
    (hpc : pcOf r + 1 < 2 ^ w) :
    ∃ r' ds' bh',
      (ievl NP hNP (itProg bP SpP C (qB bB) (gB src) (j + 1)) (some (r, m, t), ds, bh) D S i).1 =
        (some (r', m, t ++ (relT bP (S i) ++ [(false, src + (j + 1))])), ds', bh') ∧
      (∀ k : Fin NP, (ievl NP hNP (itProg bP SpP C (qB bB) (gB src) (j + 1)) (some (r, m, t), ds, bh) D S i).2.1 k =
        Function.update mL (bB + j) ((getDS r).hx 0) k) ∧
      StX r' r ∧ gcnt r' ≤ gcnt r + (S i).length ∧ r' lxR = Word.ofNat w (j + 1 + 1) ∧ pcOf r' = 0 ∧
      (getDS r').hx 0 = m (src + (j + 1)) ∧
      cntQ (itProg bP SpP C (qB (w := w) bB) (gB src) (j + 1)) = 1 := by
  have hBw : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  have hAR : AddrRun NP (qB (w := w) bB (j + 1)) (getDS r) mL := by
    intro q hq
    simp only [qB, lexec, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact hA
  have hs : startU ((some (r, m, t), ds, bh) : CS w) = (some (r, m, t), getDS r, []) := rfl
  have e := ievl_dopProg NP hNP bP SpP S (qB bB (j + 1)) C (some (r, m, t), ds, bh) D mL i hD (by rw [hs]; exact hAR)
  rw [hs] at e
  have hseg : seg S (qB (w := w) bB (j + 1)) (getDS r) mL i = [(mL (bB + j), S i)] := rfl
  have hgk : gok SpP C (gcnt r) (seg S (qB (w := w) bB (j + 1)) (getDS r) mL i) = true := by
    rw [hseg]; simp only [gok, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hg1, hg2⟩
  simp only at e
  rw [finD_ok bP SpP _ _ _ _ _ _ _ hgk] at e
  set R := dctl (qB (w := w) bB (j + 1)) r (seg S (qB (w := w) bB (j + 1)) (getDS r) mL i) with hR
  obtain ⟨hst, hpcR, -⟩ := dctl_props (qB (w := w) bB (j + 1)) r (seg S (qB (w := w) bB (j + 1)) (getDS r) mL i)
    (by simpa [qB] using hpc)
  set s1 : DS w := { getDS R with hx := fun _ => m (src + (j + 1)) } with hs1
  refine ⟨nxL R (j + 1) s1, (lexec (qB (w := w) bB (j + 1)) (getDS r) mL).1,
    seg S (qB (w := w) bB (j + 1)) (getDS r) mL i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold itProg
    rw [ievl_append_full, e.1]
    simp only [ievl, detU_some, Flat.glS, gB]
    simp only [hseg, trs, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
    rfl
  · intro k
    unfold itProg
    rw [ievl_append_full]
    simp only [ievl]
    rw [e.2.1 k]; rfl
  · intro i h1 h2 h3 h4 h5 h6
    rw [stX_nxL R (j + 1) _ i h1 h2 h3 h4 h5 h6]
    exact hst i h1 h2 h3 h4 h5
  · rw [gcnt_nxL]
    refine le_trans (gcnt_dctl_le _ _ _) ?_
    rw [hseg]; simp
  · simp only [nxL, setPc, setLx]
    rw [Function.update_of_ne (by decide), Function.update_self]
  · exact pc_nxL _ _ _
  · rw [Flat.getDS_nxL, nrm_eq_of_bd hBw hw s1 ⟨(bd_getDS R).1, (bd_getDS R).2.1, (bd_getDS R).2.2⟩]
  · simp [itProg, cntQ_append, cntQ_dopProg, cntQ, qB, Dict.cnt]
theorem ievl_itB0 (S : ℕ → Trace) (C bB src : ℕ) (hw : 1 ≤ w) (r : Regs w 1021) (m : Mem w) (t : Trace)
    (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (mL : Mem w) (i : ℕ) (hD : ∀ k : Fin NP, D k = mL k) :
    ∃ r' ds' bh',
      (ievl NP hNP (itProg bP SpP C (qB bB) (gB src) 0) (some (r, m, t), ds, bh) D S i).1 =
        (some (r', m, t ++ [(false, src + 0)]), ds', bh') ∧
      (∀ k : Fin NP, (ievl NP hNP (itProg bP SpP C (qB bB) (gB src) 0) (some (r, m, t), ds, bh) D S i).2.1 k =
        mL k) ∧
      StX r' r ∧ gcnt r' = gcnt r ∧ r' lxR = Word.ofNat w (0 + 1) ∧ pcOf r' = 0 ∧
      (getDS r').hx 0 = m (src + 0) ∧ cntQ (itProg bP SpP C (qB (w := w) bB) (gB src) 0) = 0 := by
  have hBw : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  have hAR : AddrRun NP (qB (w := w) bB 0) (getDS r) mL := by
    intro q hq; simp [qB, lexec] at hq
  have hs : startU ((some (r, m, t), ds, bh) : CS w) = (some (r, m, t), getDS r, []) := rfl
  have e := ievl_dopProg NP hNP bP SpP S (qB bB 0) C (some (r, m, t), ds, bh) D mL i hD (by rw [hs]; exact hAR)
  rw [hs] at e
  have hseg : seg S (qB (w := w) bB 0) (getDS r) mL i = [] := rfl
  have hgk : gok SpP C (gcnt r) (seg S (qB (w := w) bB 0) (getDS r) mL i) = true := by rw [hseg]; rfl
  simp only at e
  rw [finD_ok bP SpP _ _ _ _ _ _ _ hgk] at e
  have hR : dctl (qB (w := w) bB 0) r (seg S (qB (w := w) bB 0) (getDS r) mL i) = r := rfl
  rw [hR] at e
  set s1 : DS w := { getDS r with hx := fun _ => m (src + 0) } with hs1
  refine ⟨nxL r 0 s1, (lexec (qB (w := w) bB 0) (getDS r) mL).1,
    seg S (qB (w := w) bB 0) (getDS r) mL i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold itProg
    rw [ievl_append_full, e.1]
    simp only [ievl, detU_some, Flat.glS, gB]
    simp only [hseg, trs, List.map_nil, List.flatten_nil, relT, List.append_nil]
    rfl
  · intro k
    unfold itProg
    rw [ievl_append_full]
    simp only [ievl]
    rw [e.2.1 k]; rfl
  · exact stX_nxL r 0 _
  · exact gcnt_nxL _ _ _
  · simp only [nxL, setPc, setLx]
    rw [Function.update_of_ne (by decide), Function.update_self]
  · exact pc_nxL _ _ _
  · rw [Flat.getDS_nxL, nrm_eq_of_bd hBw hw s1 ⟨(bd_getDS r).1, (bd_getDS r).2.1, (bd_getDS r).2.2⟩]
  · simp [itProg, cntQ_append, cntQ_dopProg, cntQ, qB, Dict.cnt]
def bwB (mL m : Mem w) (bB src j k : ℕ) : Mem w := fun y =>
  if bB + j ≤ y ∧ y < bB + j + k then m (src + (y - bB)) else mL y
def trB (bP src j k i : ℕ) (S : ℕ → Trace) : Trace :=
  ((List.range k).map fun l => relT bP (S (i + l)) ++ [(false, src + (j + 1 + l))]).flatten
theorem bwB_zero (mL m : Mem w) (bB src j : ℕ) : bwB mL m bB src j 0 = mL := by
  funext y; simp only [bwB]; rw [if_neg (by omega)]
theorem bwB_succ (mL m : Mem w) (bB src j k : ℕ) :
    bwB (Function.update mL (bB + j) (m (src + j))) m bB src (j + 1) k = bwB mL m bB src j (k + 1) := by
  funext y; simp only [bwB]
  by_cases h1 : bB + (j + 1) ≤ y ∧ y < bB + (j + 1) + k
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : y = bB + j
    · subst h2; rw [Function.update_self, if_pos (by omega)]; congr 1; omega
    · rw [Function.update_of_ne h2, if_neg (by omega)]
theorem trB_succ (bP src j k i : ℕ) (S : ℕ → Trace) :
    trB bP src j (k + 1) i S = (relT bP (S i) ++ [(false, src + (j + 1))]) ++ trB bP src (j + 1) k (i + 1) S := by
  simp only [trB, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons, Nat.add_zero]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp]
  rw [show i + (l + 1) = i + 1 + l by omega, show j + 1 + (l + 1) = j + 1 + 1 + l by omega]
theorem ievl_bl (S : ℕ → Trace) (C bB src : ℕ) (hw : 1 ≤ w) : ∀ (k j : ℕ) (r : Regs w 1021) (m : Mem w)
    (t : Trace) (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (mL : Mem w) (i : ℕ),
    (∀ k : Fin NP, D k = mL k) → (∀ l < k, bB + j + l < NP) →
    gokT SpP C (gcnt r) ((List.range k).map fun l => S (i + l)) = true → pcOf r = 0 → j + k + 1 < 2 ^ w →
    (getDS r).hx 0 = m (src + j) →
    ∃ r' ds' bh',
      (ievl NP hNP ((List.range' (j + 1) k).flatMap (itProg bP SpP C (qB bB) (gB src))) (some (r, m, t), ds, bh)
          D S i).1 = (some (r', m, t ++ trB bP src j k i S), ds', bh') ∧
      (∀ k' : Fin NP, (ievl NP hNP ((List.range' (j + 1) k).flatMap (itProg bP SpP C (qB bB) (gB src)))
          (some (r, m, t), ds, bh) D S i).2.1 k' = bwB mL m bB src j k k') ∧
      StX r' r ∧ gcnt r' ≤ gcnt r + (((List.range k).map fun l => S (i + l)).map List.length).sum ∧
      (0 < k → r' lxR = Word.ofNat w (j + k + 1)) ∧ pcOf r' = 0 ∧ (getDS r').hx 0 = m (src + (j + k)) ∧
      cntQ ((List.range' (j + 1) k).flatMap (itProg bP SpP C (qB (w := w) bB) (gB src))) = k := by
  intro k
  induction k with
  | zero =>
    intro j r m t ds bh D mL i hD _ _ hpc _ hhx
    refine ⟨r, ds, bh, ?_, fun k' => by rw [bwB_zero]; exact hD k', fun _ _ _ _ _ _ _ => rfl, by simp,
      fun h => absurd h (by omega), hpc, by rw [Nat.add_zero]; exact hhx, rfl⟩
    simp [ievl, trB]
  | succ k ih =>
    intro j r m t ds bh D mL i hD hA hg hpc hjk hhx
    have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    simp only [List.range_succ_eq_map, List.map_cons, Nat.add_zero, gokT, Bool.and_eq_true,
      decide_eq_true_eq] at hg
    obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hg
    obtain ⟨r1, ds1, bh1, e1, e2, s1, g1, l1, p1, x1, c1⟩ := ievl_itBs NP hNP bP SpP S C bB src j hw r m t ds bh D mL i hD
      (by simpa using hA 0 (by omega)) hg1 hg2 (by rw [hpc]; exact h1)
    rw [hhx] at e2
    have hrest : (List.map (fun l => S (i + l)) (List.map Nat.succ (List.range k))) =
        (List.range k).map fun l => S (i + 1 + l) := by
      simp only [List.map_map]; exact List.map_congr_left fun l _ => by simp only [Function.comp]; congr 1; omega
    rw [hrest] at hg3
    obtain ⟨r2, ds2, bh2, f1, f2, s2, g2, l2, p2, x2, c2⟩ := ih (j + 1) r1 m _ ds1 bh1 _
      (Function.update mL (bB + j) (m (src + j))) (i + 1) e2
      (fun l hl => by have := hA (l + 1) (by omega); omega)
      (gokT_mono SpP C _ _ _ (by omega) hg3) p1 (by omega) x1
    have hfl : (List.range' (j + 1) (k + 1)).flatMap (itProg bP SpP C (qB (w := w) bB) (gB src)) =
        itProg bP SpP C (qB bB) (gB src) (j + 1) ++
          (List.range' (j + 1 + 1) k).flatMap (itProg bP SpP C (qB bB) (gB src)) := by
      rw [List.range'_succ, List.flatMap_cons]
    refine ⟨r2, ds2, bh2, ?_, ?_, stX_trans s2 s1, ?_, fun _ => ?_, p2, ?_, ?_⟩
    · rw [hfl, ievl_append_full, e1, c1, f1, trB_succ, List.append_assoc]
    · intro k'
      rw [hfl, ievl_append_full, e1, c1, f2 k', bwB_succ]
    · refine le_trans g2 ?_
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.sum_cons, hrest]
      simp only [Nat.add_zero]
      omega
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have : r2 = r1 := by
          have := f1
          simp only [List.range'_zero, List.flatMap_nil, ievl, Prod.mk.injEq, Option.some.injEq] at this
          exact this.1.1.symm
        rw [this, l1]
      · rw [l2 hk]; congr 1; omega
    · rw [x2]; congr 2; omega
    · rw [hfl, cntQ_append, c1, c2]; omega
end bl
section tail
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP) (c : ℕ)
theorem sBl_prog (hnB : p.nB c + 1 < 2 ^ w) (hCB : p.CB c < 2 ^ w * 2 ^ w)
    (hsr : ∀ j < p.nB c + 1, Av a (p.src + j)) (v : (pfD_sBl a p O hw fP hdis c hnB hCB hsr).V) :
    (pfD_sBl a p O hw fP hdis c hnB hCB hsr).prog v =
      (List.range (p.nB c + 1)).flatMap (itProg a.baseP a.SpP (p.CB c) (qB p.bB) (gB p.src)) := by
  unfold pfD_sBl
  apply loop_prog
noncomputable def r27 (c : ℕ) (rh : Regs w 1021) (m1 : Mem w) : Regs w 1021 :=
  bI (setLx (ldW a.sbP (setLx (setPh (PerfORAM.EmbedR.setIdx (cpreR 24 rh) (p.cC c).length) 26) 0) m1 990) 990)
noncomputable def tailProg (c : ℕ) (v : OblivCircuit.Circuit.Tape (p.cC c)) : List (PIns (CS w) w) :=
  [PIns.up (detU fun r m => (PerfORAM.EmbedR.setIdx (cpreR 24 r) (p.cC c).length,
      OblivCircuit.Circuit.run (p.cC c) v m, [] ++ PerfORAM.EmbedR.circTrace (p.cC c)))] ++
    ([PIns.up (detU fun r m => (setLx (setPh r 26) 0, m, []))] ++
    ([PIns.up (detU fun r m => (bI (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))] ++
    ((List.range (p.nB c + 1)).flatMap (itProg a.baseP a.SpP (p.CB c) (qB p.bB) (gB p.src)) ++
    ([PIns.up (detU fun r m => (setPh r 11, m, []))] ++ [PIns.up (detU fun r m => (ansU r, m, []))]))))
variable (NP : ℕ) (hNP : 0 < NP)
theorem ievl_det1 (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (q : List (PIns (CS w) w))
    (r : Regs w 1021) (m : Mem w) (t : Trace) (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (S : ℕ → Trace)
    (i : ℕ) :
    (ievl NP hNP ([PIns.up (detU d)] ++ q) (some (r, m, t), ds, bh) D S i).1 =
      (ievl NP hNP q (some ((d r m).1, (d r m).2.1, t ++ (d r m).2.2), ds, bh) D S i).1 ∧
    (ievl NP hNP ([PIns.up (detU d)] ++ q) (some (r, m, t), ds, bh) D S i).2.1 =
      (ievl NP hNP q (some ((d r m).1, (d r m).2.1, t ++ (d r m).2.2), ds, bh) D S i).2.1 := by
  rw [ievl_append_full, ievl_detU1]; exact ⟨rfl, rfl⟩
theorem ievl_tail (S : ℕ → Trace) (hw1 : 1 ≤ w) (v : OblivCircuit.Circuit.Tape (p.cC c)) (rh : Regs w 1021)
    (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (mL : Mem w) (i : ℕ)
    (hD : ∀ k : Fin NP, D k = mL k) (hA : ∀ l < p.nB c, p.bB + l < NP)
    (hg : gokT a.SpP (p.CB c) (gcnt (r27 a p c rh (OblivCircuit.Circuit.run (p.cC c) v mh)))
      ((List.range (p.nB c)).map fun l => S (i + l)) = true)
    (hnB : p.nB c + 1 < 2 ^ w) :
    ∃ r4 ds' bh',
      (ievl NP hNP (tailProg a p c v) (some (rh, mh, t), ds, bh) D S i).1 =
        (some (ansU (setPh r4 11), OblivCircuit.Circuit.run (p.cC c) v mh,
          t ++ (PerfORAM.EmbedR.circTrace (p.cC c) ++ (ldTr a.sbP 990 ++
            ((false, p.src + 0) :: trB a.baseP p.src 0 (p.nB c) i S)))), ds', bh') ∧
      (∀ k : Fin NP, (ievl NP hNP (tailProg a p c v) (some (rh, mh, t), ds, bh) D S i).2.1 k =
        bwB mL (OblivCircuit.Circuit.run (p.cC c) v mh) p.bB p.src 0 (p.nB c) k) ∧
      StX r4 (r27 a p c rh (OblivCircuit.Circuit.run (p.cC c) v mh)) ∧
      gcnt r4 ≤ gcnt (r27 a p c rh (OblivCircuit.Circuit.run (p.cC c) v mh)) +
        (((List.range (p.nB c)).map fun l => S (i + l)).map List.length).sum ∧
      cntQ (tailProg a p c v) = p.nB c := by
  have hfl : (List.range (p.nB c + 1)).flatMap (itProg a.baseP a.SpP (p.CB c) (qB (w := w) p.bB) (gB p.src)) =
      itProg a.baseP a.SpP (p.CB c) (qB p.bB) (gB p.src) 0 ++
        (List.range' (0 + 1) (p.nB c)).flatMap (itProg a.baseP a.SpP (p.CB c) (qB p.bB) (gB p.src)) := by
    rw [List.range_eq_range', List.range'_succ, List.flatMap_cons]
  obtain ⟨r1, ds1, bh1, e1, e2, s1, g1, l1, p1, x1, c1⟩ := ievl_itB0 NP hNP a.baseP a.SpP S (p.CB c) p.bB p.src hw1
    (r27 a p c rh (OblivCircuit.Circuit.run (p.cC c) v mh)) (OblivCircuit.Circuit.run (p.cC c) v mh) _ ds bh D mL i hD
  have g1' := g1
  simp only [r27] at e1 e2
  obtain ⟨r2, ds2, bh2, f1, f2, s2, g2, l2, p2, x2, c2⟩ := ievl_bl NP hNP a.baseP a.SpP S (p.CB c) p.bB p.src hw1
    (p.nB c) 0 r1 (OblivCircuit.Circuit.run (p.cC c) v mh) _ ds1 bh1 _ mL
    (i + cntQ (itProg a.baseP a.SpP (p.CB c) (qB (w := w) p.bB) (gB p.src) 0)) e2
    (fun l hl => by have := hA l hl; omega) (by rw [c1, Nat.add_zero, g1']; exact hg) p1 (by omega) x1
  refine ⟨r2, ds2, bh2, ?_, ?_, stX_trans s2 s1, ?_, ?_⟩
  · simp only [tailProg, hfl, List.append_assoc]
    rw [(ievl_det1 NP hNP _ _ _ _ _ _ _ _ _ _).1, (ievl_det1 NP hNP _ _ _ _ _ _ _ _ _ _).1,
      (ievl_det1 NP hNP _ _ _ _ _ _ _ _ _ _).1]
    dsimp only
    rw [ievl_append_full, e1, ievl_append_full, f1, (ievl_det1 NP hNP _ _ _ _ _ _ _ _ _ _).1]
    dsimp only
    rw [ievl_detU1]
    simp only [c1, Nat.add_zero, List.append_assoc, List.nil_append, List.singleton_append, List.append_nil]
  · intro k
    simp only [tailProg, hfl, List.append_assoc]
    rw [(ievl_det1 NP hNP _ _ _ _ _ _ _ _ _ _).2, (ievl_det1 NP hNP _ _ _ _ _ _ _ _ _ _).2,
      (ievl_det1 NP hNP _ _ _ _ _ _ _ _ _ _).2]
    dsimp only
    rw [ievl_append_full, e1, ievl_append_full, f1, (ievl_det1 NP hNP _ _ _ _ _ _ _ _ _ _).2]
    dsimp only
    rw [ievl_detU1]
    exact f2 k
  · rw [← g1']; simpa [c1] using g2
  · simp only [tailProg, cntQ_append, hfl, c1, c2, cntQ, Nat.zero_add, Nat.add_zero]
end tail
end Headline.WRelR7
end
section
set_option autoImplicit false
namespace Headline.WRelR8
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5 Headline.WRelR6 Headline.WRelR7
variable {w : ℕ}
section data
theorem arr_bwB (mL m : Mem w) (bB src nE : ℕ) :
    arr (bwB mL m bB src 0 (3 * nE)) bB nE = arr m src nE := by
  unfold arr
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  funext k
  have hk := k.isLt
  simp only [entAt, bwB]
  rw [if_pos (by omega)]
  congr 1; omega
theorem trB_shift (bP src j k i : ℕ) (S : ℕ → Trace) :
    trB bP src j k i S = trB bP src j k 0 (fun l => S (i + l)) := by
  simp only [trB, Nat.zero_add]
variable (a : APar w) (p : RPar w)
theorem trBL_eq (c' : ℕ) (S : ℕ → Trace) :
    WRelQ.trBL a p c' S = (false, p.src + 0) :: trB a.baseP p.src 0 (p.nB c') 0 S := by
  simp only [WRelQ.trBL, trB, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
  simp only [if_true, List.nil_append, List.singleton_append, List.cons.injEq, true_and]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.zero_add]
  congr 3; omega
theorem kf_ldW (sb : ℕ) (r : Regs w 1021) (m : Mem w) : KF (ldW sb r m 990) r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ldW] <;> rw [if_neg (by decide)]
theorem kf_restoreG (r : Regs w 1021) : KF (restoreG r) r := by
  unfold restoreG
  exact kf_trans (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
    (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
theorem kf_bI (r : Regs w 1021) : KF (bI r) r := by
  unfold bI
  exact kf_trans (kf_setMd _ _) (kf_trans (kf_setPc _ _) (kf_trans (kf_setLx _ _) (kf_trans (kf_restoreG _)
    (kf_setPh _ _))))
theorem kf_r27 (c : ℕ) (rh : Regs w 1021) (m1 : Mem w) : KF (r27 a p c rh m1) rh := by
  unfold r27
  exact kf_trans (kf_bI _) (kf_trans (kf_setLx _ _) (kf_trans (kf_ldW _ _ _) (kf_trans (kf_setLx _ _)
    (kf_trans (kf_setPh _ _) (kf_trans (kf_setIdx _ _) (kf_cpreR _ _))))))
theorem gcnt_bI (r : Regs w 1021) : gcnt (bI r) = pgcnt r := by
  simp (config := {decide := true}) only [gcnt, pgcnt, bI, restoreG, setMd, setPc, setLx, setPh,
    Function.update_apply, pgLo, pgHi, gLo, gHi, phR, lxR, pcR, mdR, cR, if_true, if_false]
theorem pgcnt_ldW0 (sb : ℕ) (r : Regs w 1021) (m : Mem w) : pgcnt (ldW sb r m 990) = pgcnt r := by
  unfold pgcnt ldW; rw [if_neg (by decide), if_neg (by decide)]
theorem pgcnt_pre24 (k : ℕ) (rh : Regs w 1021) :
    pgcnt (setLx (setPh (PerfORAM.EmbedR.setIdx (cpreR 24 rh) k) 26) 0) = pgcnt rh := by
  unfold setLx setPh PerfORAM.EmbedR.setIdx cpreR CPhase.cpre setLx setPh PerfORAM.EmbedR.setIdx zW
  rw [pg_upd _ _ _ (by decide) (by decide), pg_upd _ _ _ (by decide) (by decide),
    pg_upd _ _ _ (by decide) (by decide), pg_upd _ _ _ (by decide) (by decide),
    pg_upd _ _ _ (by decide) (by decide), pg_upd _ _ _ (by decide) (by decide),
    pg_upd _ _ _ (by decide) (by decide), pg_upd _ _ _ (by decide) (by decide),
    pg_upd _ _ _ (by decide) (by decide), pg_upd _ _ _ (by decide) (by decide), pgcnt_ldW0]
theorem gcnt_r27 (c : ℕ) (rh : Regs w 1021) (m1 : Mem w) : gcnt (r27 a p c rh m1) = pgcnt rh := by
  unfold r27
  rw [gcnt_bI, pgcnt_ld, pgcnt_pre24]
theorem gcnt_ansU11 (r : Regs w 1021) : gcnt (ansU (setPh r 11)) = gcnt r := by
  simp (config := {decide := true}) only [gcnt, ansU, setPh, Function.update_apply, if_false]
theorem an_ansU11 (r : Regs w 1021) : ansU (setPh r 11) 0 = r anR := by
  simp (config := {decide := true}) only [ansU, setPh, Function.update_apply, if_false, if_true]
end data
theorem readArr_view (b Sp o k : ℕ) (mem : Mem w) (h : o + 3 * k ≤ Sp) :
    OblivHT2.readArrAt o k (view b Sp mem) = OblivHT2.readArrAt (b + o) k mem := by
  funext i
  have hi := i.isLt
  simp only [OblivHT2.readArrAt, view]
  congr 1; funext j
  have hj := j.isLt
  rw [if_pos (by omega)]
  congr 1; omega
section gd
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon a p m₁ m₂) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
def TgtS (c : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (mh : Mem w) : Prop :=
  ∀ x, ω.sl ((c + 1) / b.P0) = .real x →
    x.S₁ = OblivHT2.readArrAt (3 * n ((c + 1) / b.P0)) m₁
      (view (a.cbase (p.tj (c + 1))) (a.cSp (p.tj (c + 1))) mh) ∧
    x.S₂ = OblivHT2.readArrAt (3 * n ((c + 1) / b.P0) + 3 * m₁) m₂
      (view (a.cbase (p.tj (c + 1))) (a.cSp (p.tj (c + 1))) mh)
def GoodQ (c : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) : Prop :=
  ∃ (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w),
    x.1.2 = (some (rh, mh, t), ds, bh) ∧
    x.1.1 = ω.r.h ∧ ω.r.c = c + 1 ∧ Z 24 (c + 1) rh ∧
    x.2.2 = ω.r.ip ∧ ω.r.ip = b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + Pb.nA c ∧ ω.r.L = b.L ∧
    pgcnt rh ≤ sumLen b.L x.2.2 ∧ t = ω.r.tr ∧ rh anR = ω.r.an ∧
    DM a p R Pb b A n M fu Tl Sim κ mU mν mG c ω x.2.1 mh ∧
    (c + 1 < b.T → TgtG a p Pb b O A n M fu Tl Sim κ mU mν mG c ω mh) ∧
    TgtS a p Pb b A n M fu Tl Sim κ mU mν mG c ω mh ∧
    (∀ j < a.L, a.full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) → c + 1 < b.T →
      SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j ω mh) ∧
    (∀ q ∈ ω.r.lg, q.1 ≤ c) ∧ VLog b.P0 c ω.r
theorem goodQ_of_P (c : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodP a p R Pb b O A n M fu Tl Sim κ mU mν mG c ω x) :
    GoodQ a p R Pb b O A n M fu Tl Sim κ mU mν mG c ω x := by
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hZ, hi, hip, hLL, hpg, ht, han, hDM, hTg, hS, hlg, hVL⟩ := hG
  refine ⟨rh, mh, t, ds, bh, hx, hh, hcc, hZ, hi, hip, hLL, hpg, ht, han, hDM, fun _ => hTg, ?_, hS, hlg, hVL⟩
  intro y hy
  obtain ⟨y', h1, -, h3, -, -, -, -, -, -, h10, h11⟩ := hTg
  rw [hy] at h1
  cases h1
  rw [← h3]
  exact ⟨h10, h11⟩
theorem gd_rel (c : ℕ) (v : OblivCircuit.Circuit.Tape (p.cC (c + 1))) (H : HypD a p R Pb b n c v)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodQ a p R Pb b O A n M fu Tl Sim κ mU mν mG c ω x) :
    GoodB a Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O (c + 1)
      { ω with r := WOL.stD Pb c ω.r }
      (cstep a.NP a.hNP (fun k => b.L.getD k []) ((tailProg a p (c + 1) v).map liftH ++ [PIns.up (endU c)]) x) := by
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hZ, hi, hip, hLL, hpg, ht, han, hDM, hTg, hTS, hS, hlg, hVL⟩ := hG
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hDM
  subst hx
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk, mx, tA, hxB, hvI, hd2⟩ := hDM
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; have := H.hw; norm_num at this)
  set S : ℕ → Trace := fun k => b.L.getD k [] with hSdef
  set m1 := OblivCircuit.Circuit.run (p.cC (c + 1)) v mh with hm1
  have hg : gokT a.SpP (p.CB (c + 1)) (gcnt (r27 a p (c + 1) rh m1))
      ((List.range (p.nB (c + 1))).map fun l => S (i + l)) = true := by
    rw [gcnt_r27]
    refine gokT_mono _ _ _ _ _ hpg ?_
    rw [hi, hip]; exact H.gk
  obtain ⟨r4, ds', bh', e1, e2, hsx, hg4, hc4⟩ :=
    ievl_tail a p (c + 1) a.NP a.hNP S hw1 v rh mh t ds bh D mL i hDm H.hA hg H.hnBw
  have hKF : KF r4 rh := kf_trans (kf_of_stX hsx) (kf_r27 a p (c + 1) rh m1)
  have hok4 : Ok (c + 1) (setPh r4 11) := ok_setPh _ _ (kf_ok hKF hZ.2.2)
  have hHalt : Halted (c + 1) (ansU (setPh r4 11)) := ansU_props H.hw (c + 1) _ hok4
  set tr4 := t ++ (PerfORAM.EmbedR.circTrace (p.cC (c + 1)) ++ (ldTr a.sbP 990 ++
    ((false, p.src + 0) :: trB a.baseP p.src 0 (p.nB (c + 1)) i S))) with htr4
  have ecs : cstep a.NP a.hNP S ((tailProg a p (c + 1) v).map liftH ++ [PIns.up (endU c)])
      ((hh0, (some (rh, mh, t), ds, bh)), D, i) =
      ((hh0 ++ [(ansU (setPh r4 11) 0, tr4)], (some (ansU (setPh r4 11), m1, tr4), ds', bh')),
        (fun k : Fin a.NP => bwB mL m1 p.bB p.src 0 (p.nB (c + 1)) k), i + p.nB (c + 1)) := by
    rw [cstep_append, cstep_up, cstep_nil]
    simp only [cstep, ievl_liftH, cntQ_liftH, hc4]
    rw [e1]
    simp only [endU, if_pos hHalt, Prod.mk.injEq, true_and, and_true]
    exact ⟨rfl, funext fun k => e2 k⟩
  rw [ecs]
  have hdv : b.P0 ∣ c + 1 := Nat.dvd_of_mod_eq_zero H.P0d
  have hdiv : (c + 1) / b.P0 * b.P0 = c + 1 := Nat.div_mul_cancel hdv
  have hnB3 : p.nB (c + 1) = 3 * R.nE (c + 1) := R.hnB (c + 1)
  have harr : arr (bwB mL m1 p.bB p.src 0 (p.nB (c + 1))) b.bB (b.nEf (c + 1)) = arr m1 p.src (R.nE (c + 1)) := by
    rw [H.bB, H.nE, hnB3, arr_bwB]
  have hBO := dvInv_rebuild a p H.hS R St (c + 1) H.due σ (arr mL b.bB (b.nEf c))
    (by rw [Nat.add_sub_cancel]; exact hBok) mx hxB tA mh hd2 v
  have hfull : ∀ j < a.L, a.full (c + 1) j = true → j ≠ p.tj (c + 1) →
      a.full c j = true ∧ p.xl (c + 1) j = false := by
    intro j _ hf hjt
    rw [H.hS.full_reb (c + 1) H.due j, Nat.add_sub_cancel] at hf
    simp only [hjt, decide_false, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hf
    exact hf.1
  have htlt : p.tj (c + 1) < a.L := H.hS.tj_lt (c + 1) H.due
  have hframe : ∀ j < a.L, ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j → m1 y = mh y :=
    fun j hj y h1 h2 => H.frC j hj y h1 h2 mh
  refine ⟨ansU (setPh r4 11), m1, tr4, ds', bh', rfl, ?_, hcc, hHalt.1, hHalt.2.2, ?_, ?_, hLL, ?_, ?_, ?_, ?_,
    rfl, ?_⟩
  ·
    show hh0 ++ [(ansU (setPh r4 11) 0, tr4)] =
      ω.r.h ++ [(ω.r.an, ω.r.tr ++ Pb.trD c (fun j => ω.r.L.getD (ω.r.ip + j) []))]
    rw [an_ansU11, hKF.2.2.2, han, hh, htr4, ht, H.trD, WRelQ.trDg, trBL_eq, trB_shift, hLL, hi]
  · show i + p.nB (c + 1) = ω.r.ip + Pb.nB c
    rw [hi, H.nB]
  · show ω.r.ip + Pb.nB c = b.ipF (c + 1)
    rw [hip, H.ipS]
  · show gcnt (ansU (setPh r4 11)) ≤ sumLen b.L (i + p.nB (c + 1))
    rw [gcnt_ansU11, sumLen_add]
    rw [gcnt_r27] at hg4
    exact le_trans hg4 (Nat.add_le_add_right hpg _)
  ·
    refine ⟨bwB mL m1 p.bB p.src 0 (p.nB (c + 1)), σR p (c + 1) σ (vImg a p R (c + 1) mx),
      stR a p R St (c + 1) mh, fun _ => rfl, ?_, fun e he => by simp [WOL.stD] at he, ?_, ?_, ?_, trivial⟩
    · show Rep _ b.lv (b.cDf (c + 1)) b.bB (b.nEf (c + 1)) ([] ++ arr _ b.bB (b.nEf (c + 1)))
      rw [H.cD, List.nil_append]
      exact rep_start _ _ _ _ (by rw [harr]; exact hBO.sorted)
    · rw [harr]; exact hBO
    · intro j hj hf y hy
      change ω.sl (bt b.KL ((c + 1) / b.P0) j) = .real y at hy
      by_cases hjt : j = p.tj (c + 1)
      · subst hjt
        rw [H.btT] at hy
        obtain ⟨h1, h2⟩ := hTS y hy
        simp only [stR, Function.update_self]
        rw [h1, h2, H.nT, readArr_view _ _ _ _ _ (by have := H.stSp; omega),
          readArr_view _ _ _ _ _ (by have := H.stSp; omega), Nat.add_assoc]
      · obtain ⟨hfc, hxl⟩ := hfull j hj hf hjt
        rw [H.btS j hj hfc hxl hjt] at hy
        simp only [stR]; rw [Function.update_of_ne hjt]
        exact hSt j hj hfc y hy
    · intro j hj hf
      show MarkInv Pb (bt b.KL ((c + 1) / b.P0) j) ω.r.lg ((c + 1) / b.P0 * b.P0)
        (σR p (c + 1) σ (vImg a p R (c + 1) mx) j)
      by_cases hjt : j = p.tj (c + 1)
      · subst hjt
        rw [σR_tj, H.btT]
        have := markInv_build Pb ((c + 1) / b.P0) ω.r.lg
        rwa [H.p0] at this
      · obtain ⟨hfc, hxl⟩ := hfull j hj hf hjt
        rw [H.btS j hj hfc hxl hjt]
        refine markInv_step Pb _ ω.r.lg p (c + 1) σ _ j ⟨hxl, hjt⟩ ?_ ?_ (hMk j hj hfc) ?_
        · rw [H.p0]; exact Nat.mul_le_mul_right _ (H.btle j hj hfc)
        · exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
        · have hvI2 : ∀ k, hdFr (vImg a p R (c + 1) mx) k = hdFr (ω.r.V ++ arr mL b.bB (b.nEf c)) k :=
            fun k => by unfold hdFr; rw [hvI k]
          simp only [hvI2]; rw [hdiv]
          exact hV_of_fresh H.hS.hL hVf hBok ω.r.lg _ _ hVL
  ·
    intro j hj hf hcT
    by_cases hjt : j = p.tj (c + 1)
    · subst hjt
      obtain ⟨y, h1, h2, h3, h4, h5, -⟩ := hTg (by omega)
      have hl1 := H.lay.1 (p.tj (c + 1))
      refine ⟨y, by rw [H.btT]; exact h1, fun k hk => ?_, ?_, by rw [H.btT]; exact h4, by rw [H.btT]; exact h5⟩
      · have hk2 := k.isLt
        rw [h2 k hk, hframe _ htlt _ (by omega) (by omega)]
      · rw [h3]; funext z; simp only [view]; split_ifs with hz
        · rw [hframe _ htlt _ (by omega) (by omega)]
        · rfl
    · obtain ⟨hfc, hxl⟩ := hfull j hj hf hjt
      obtain ⟨y, h1, h2, h3, h4, h5⟩ := hS j hj hfc hxl hjt (by omega)
      have hl1 := H.lay.1 j
      have hbt := H.btS j hj hfc hxl hjt
      refine ⟨y, by rw [hbt]; exact h1, fun k hk => ?_, ?_, by rw [hbt]; exact h4, by rw [hbt]; exact h5⟩
      · have hk2 := k.isLt
        rw [h2 k hk, hframe _ hj _ (by omega) (by omega)]
      · rw [h3]; funext z; simp only [view]; split_ifs with hz
        · rw [hframe _ hj _ (by omega) (by omega)]
        · rfl
  · intro q hq
    have := hlg q hq
    omega
  · exact vl_new hdv rfl fun q hq => Nat.lt_succ_of_le (hlg q hq)
theorem goodQ_ext (c : ℕ) (hT : c + 1 = b.T)
    (hne : ∀ j < a.L, a.full c j = true → bt b.KL (c / b.P0) j ≠ (c + 1) / b.P0)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodQ a p R Pb b O A n M fu Tl Sim κ mU mν mG c ω x)
    (u : Fin (fu ((c + 1) / b.P0)) → Tape.Coin (M ((c + 1) / b.P0))) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG)
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext ((c + 1) / b.P0)) ω u) ∨
      GoodQ a p R Pb b O A n M fu Tl Sim κ mU mν mG c
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.ext ((c + 1) / b.P0)) ω u) x := by
  simp only [evg]
  split
  · rename_i xs hsl
    split
    · left; left; rfl
    · right
      obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, hZ, hi, hip, hLL, hpg, ht, han, hDM, -, -, -, hlg, hVL⟩ := hG
      refine ⟨rh, mh, t, ds, bh, hx, hh, hcc, hZ, hi, hip, hLL, hpg, ht, han, ?_, fun h => absurd h (by omega),
        ?_, fun _ _ _ _ _ h => absurd h (by omega), hlg, hVL⟩
      · refine DM_congr a p R Pb b A n M fu Tl Sim κ mU mν mG c ω _ x.2.1 mh mh rfl rfl (fun j hj hf => ?_) rfl hDM
        simp only [finW]
        rw [Function.update_of_ne (hne j hj hf)]
      · intro y hy
        simp only [finW, Function.update_self] at hy
        cases hy
  · right; exact hG
end gd
end Headline.WRelR8
end
section
set_option autoImplicit false
namespace Headline.WRelR9
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.WOram Headline.WSim Headline.WDoom Headline.WReach Headline.WSched Headline.HSched Headline.WRel Headline.WRelF
variable {w K m₁ m₂ : ℕ}
section bover
variable (P : WPar w K m₁ m₂) (O : Oracle w)
theorem reach_costB {Cb Cl Ce : ℝ} {Sp : ℕ} (X : ℕ)
    (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp) (x : WSys.XSt w K m₁ m₂)
    (hx : Reach P O X x) (r3 : Regs w K) (mem3 : Mem w) (te : Trace)
    (h : some (r3, mem3, te) ∈ ((P.M X).run O (P.fu X) (setIn x.r extractCmd) x.mem).support) :
    (x.tb.length : ℝ) ≤ Cb ∧ ∀ e ∈ x.tb, e.2 < Sp := by
  obtain ⟨I, qs, r1, mem1, hb, h1, h2, hl⟩ := hx
  have hs : some (x.tb, x.S₁, x.S₂, x.h, readArr (P.n X) mem3, te) ∈
      (realWithX m₁ m₂ (P.M X) (P.fu X) O (advQ I qs) qs.length 1).support := by
    simp only [realWithX, PMF.mem_support_bind_iff]
    refine ⟨some (r1, mem1, x.tb), by simpa [advQ] using hb, ?_⟩
    dsimp only
    rw [← h1, ← h2]
    simp only [PMF.mem_support_bind_iff]
    refine ⟨some (x.r, x.mem, x.h), hl, ?_⟩
    simp only [PMF.support_map, Set.mem_image]
    exact ⟨some (r3, mem3, te), h, rfl⟩
  have := hc O (advQ I qs) qs.length 1 _ hs
  exact ⟨this.1, fun e he => this.2.2.2 e (List.mem_append_left _ (List.mem_append_left _ he))⟩
variable (X : ℕ) (Cb : ℝ) (Sp : ℕ)
def BOver (x : WSys.XSt w K m₁ m₂) : Prop := Cb < (x.tb.length : ℝ) ∨ ∃ e ∈ x.tb, Sp ≤ e.2
def BOverXI (ω : P.St) : Prop :=
  Bad P ω ∨ ∃ x, ω.sl X = .real x ∧ Reach P O X x ∧ BOver Cb Sp x
theorem stepF_bOverXI (hX : 0 < X) (e : Ev P.Lab) (hb : e ≠ .bld X) (he : e ≠ .ext X)
    (ω : P.St) (h : BOverXI P O X Cb Sp ω) : ∀ ω' ∈ (stepF P 0 O e ω).support, BOverXI P O X Cb Sp ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hre, hov⟩
  · rcases hB with hd | hf
    · exact Or.inl (Or.inl (stepF_dead P 0 O e ω hd ω' hω'))
    · exact Or.inl (Or.inr (stepF_flag P 0 O e ω hf ω' hω'))
  by_cases hoff : e.off X
  · rw [← mkX_own P X ω, stepF_frame P 0 O X e hoff, PMF.support_map] at hω'
    obtain ⟨ω'', -, rfl⟩ := hω'
    exact Or.inr ⟨x, by rw [mkX_sl_self, hsl], hre, hov⟩
  · cases e with
    | env l => exact absurd trivial hoff
    | mrg i => exact absurd trivial hoff
    | bld i => exact absurd (by intro h; exact hb (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | ext i => exact absurd (by intro h; exact he (by rw [show i = X by simpa [Ev.off] using hoff])) hoff
    | lk i =>
      have hi : i = X := by simpa [Ev.off] using hoff
      subst hi
      rw [stepF, PMF.support_map] at hω'
      obtain ⟨o, ho, rfl⟩ := hω'
      simp only [stepN, lkS, if_neg (show ¬ i ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      rcases o' with _ | ⟨r', mem', tr⟩
      · exact Or.inl (Or.inl rfl)
      · refine Or.inr ⟨⟨x.tb, x.S₁, x.S₂, r', mem',
          x.h ++ [(combAnswer x.S₁ x.S₂ (gq P i ω) (answer r'), tr)]⟩, ?_, ?_, hov⟩
        · show (lkR P i ω x r' mem' tr).sl i = _
          simp only [lkR, Function.update_self]
        · exact reach_lk P O i x hre _ r' mem' tr ho'
theorem stepF_ext_bOverBad {Cl Ce : ℝ} (hX : 0 < X)
    (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp) (ω : P.St) (h : BOverXI P O X Cb Sp ω) :
    ∀ ω' ∈ (stepF P 0 O (.ext X) ω).support, Bad P ω' := by
  intro ω' hω'
  rcases h with hB | ⟨x, hsl, hre, hov⟩
  · rcases hB with hd | hf
    · exact Or.inl (stepF_dead P 0 O _ ω hd ω' hω')
    · exact Or.inr (stepF_flag P 0 O _ ω hf ω' hω')
  rw [stepF, PMF.support_map] at hω'
  obtain ⟨o, ho, rfl⟩ := hω'
  simp only [stepN, extS, if_neg (show ¬ X ≤ 0 by omega), hsl, PMF.support_map, Set.mem_image] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rcases o' with _ | ⟨r3, mem3, te⟩
  · exact Or.inl rfl
  · exfalso
    obtain ⟨hcb, hsp⟩ := reach_costB P O X hc x hre r3 mem3 te ho'
    rcases hov with hlt | ⟨e, he, hle⟩
    · exact absurd hcb (not_le.2 hlt)
    · have := hsp e he; omega
theorem runF_bOverXI (hX : 0 < X) : ∀ (l : List (Ev P.Lab)), (∀ e ∈ l, e ≠ .bld X ∧ e ≠ .ext X) →
    ∀ ω, BOverXI P O X Cb Sp ω → ∀ ω' ∈ (runF P 0 O l ω).support, BOverXI P O X Cb Sp ω'
  | [], _, ω, h, ω', hω' => by
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at hω'; subst hω'; exact h
  | e :: l, hl, ω, h, ω', hω' => by
    rw [runF, PMF.mem_support_bind_iff] at hω'
    obtain ⟨ω1, h1, h2⟩ := hω'
    have he := hl e (List.mem_cons_self ..)
    exact runF_bOverXI hX l (fun e' h' => hl e' (List.mem_cons_of_mem _ h')) ω1
      (stepF_bOverXI P O X Cb Sp hX e he.1 he.2 ω h ω1 h1) ω' h2
theorem doom_bcost {Cl Ce : ℝ} (hX : 0 < X) (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp)
    (l₁ l₂ : List (Ev P.Lab)) (hl : ∀ e ∈ l₁, e ≠ .bld X ∧ e ≠ .ext X) (ω : P.St)
    (h : BOverXI P O X Cb Sp ω) : Doom P O (l₁ ++ Ev.ext X :: l₂) ω := by
  refine (doom_append P O l₁ _ ω).2 fun ω1 h1 => ?_
  have h1' := runF_bOverXI P O X Cb Sp hX l₁ hl ω h ω1 h1
  refine (doom_append P O [Ev.ext X] l₂ ω1).2 fun ω2 h2 => ?_
  have hb : Bad P ω2 := by
    rw [runF, PMF.mem_support_bind_iff] at h2
    obtain ⟨ω3, h3, h4⟩ := h2
    rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h4
    rw [h4]
    exact stepF_ext_bOverBad P O X Cb Sp hX hc ω1 h1' ω3 h3
  exact bad_doom P O l₂ ω2 hb
end bover
section schedb
variable {Lab : Type} (P0 K : ℕ) (G : Glue Lab) (T : ℕ)
theorem noBE_append {X : ℕ} {l₁ l₂ : List (Ev Lab)} (h₁ : NoBE X l₁) (h₂ : NoBE X l₂) : NoBE X (l₁ ++ l₂) :=
  fun e he => (List.mem_append.1 he).elim (h₁ e) (h₂ e)
theorem noBE_envs (X : ℕ) (l : List Lab) : NoBE X (envs l) := by
  intro e he
  simp only [envs, List.mem_map] at he
  obtain ⟨_, -, rfl⟩ := he
  exact ⟨nofun, nofun⟩
theorem restL_zero_split (c : ℕ) : ∀ j ≤ K,
    restL P0 K G T c 0 = (List.range j).flatMap (lvl P0 K G T c) ++ restL P0 K G T c j
  | 0, _ => by simp
  | j + 1, hj => by
    rw [restL_zero_split c j (by omega), restL_of_lt P0 K G T c (show j < K by omega), List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.append_assoc]
theorem noBE_lvl {c i j : ℕ} (hij : i ≠ j) (hj : fullR K (c / P0) j = true) :
    NoBE (bt K (c / P0) j) (lvl P0 K G T c i) := by
  unfold lvl
  refine noBE_append (noBE_envs _ _) ?_
  split
  · rename_i hi
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨nofun, nofun⟩
    · unfold extIf at he
      split at he
      · rw [List.mem_singleton] at he
        subst he
        exact ⟨nofun, fun h => hij (bt_inj hi hj (Ev.ext.inj h))⟩
      · exact absurd he (List.not_mem_nil)
  · intro e he; exact absurd he (List.not_mem_nil)
variable {P0 K}
theorem sched_bld (hP : 0 < P0) (hK : 0 < K) {c : ℕ} (hcT : c < T) (hd : due P0 (c + 1) = true) :
    ∃ l₁ l₂, ((if c + 1 = T then [Ev.ext ((c + 1) / P0)] else []) ++ envs (G.gd c)) ++
        restA P0 K G T (c + 1) = l₁ ++ Ev.ext ((c + 1) / P0) :: l₂ ∧ NoBE ((c + 1) / P0) l₁ := by
  have hX1 : 1 ≤ (c + 1) / P0 := by
    simp only [due, decide_eq_true_eq] at hd
    exact (Nat.one_le_div_iff hP).2 (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd.2))
  by_cases hT : c + 1 = T
  · refine ⟨[], envs (G.gd c) ++ restA P0 K G T (c + 1), ?_, fun _ h => (List.not_mem_nil h).elim⟩
    rw [if_pos hT]; simp
  have hlt : c + 1 < T := by omega
  rw [if_neg hT, List.nil_append, restA_of_lt P0 K G T hlt]
  set X := (c + 1) / P0 with hXd
  set j := tgt K X with hj
  have hjK : j < K := tgt_lt hK X
  have hfull : fullR K X j = true := by
    obtain ⟨r', hr'⟩ : ∃ r', X = r' + 1 := ⟨X - 1, by omega⟩
    rw [hj, hr']; simp [fullR]
  have hbt : bt K X j = X := bt_tgt K hX1
  obtain ⟨l₁', l₂, he, hno⟩ := sched_fact G T hP hK (c := c + 1) (j := j) hlt hfull
  rw [← hXd, hbt] at he hno
  rw [restL_zero_split P0 K G T (c + 1) j hjK.le, restL_of_lt P0 K G T (c + 1) hjK]
  have hl : lvl P0 K G T (c + 1) j = envs (G.gl (c + 1) j) ++ Ev.lk X :: extIf P0 K T (c + 1) X := by
    unfold lvl; rw [← hXd, if_pos hfull, hbt]
  rw [hl]
  refine ⟨envs (G.gd c) ++ (envs (G.ga (c + 1)) ++ ((List.range j).flatMap (lvl P0 K G T (c + 1)) ++
    (envs (G.gl (c + 1) j) ++ Ev.lk X :: l₁'))), l₂, ?_, ?_⟩
  · simp only [List.append_assoc, List.cons_append]
    rw [he]
  · refine noBE_append (noBE_envs _ _) (noBE_append (noBE_envs _ _) (noBE_append ?_
      (noBE_append (noBE_envs _ _) ?_)))
    · intro e he'
      obtain ⟨i, hi, hei⟩ := List.mem_flatMap.1 he'
      rw [List.mem_range] at hi
      have := noBE_lvl P0 K G T (c := c + 1) (i := i) (j := j) (by omega) (by rw [← hXd]; exact hfull)
      rw [← hXd, hbt] at this
      exact this e hei
    · intro e he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact ⟨nofun, nofun⟩
      · exact hno e he'
end schedb
section doomb
variable (P : WPar w K m₁ m₂) (O : Oracle w) (G : Glue P.Lab) (P0 KL T : ℕ)
theorem doom_bld (hP : 0 < P0) (hK : 0 < KL) {c : ℕ} (hcT : c < T) (hd : due P0 (c + 1) = true)
    {Cb Cl Ce : ℝ} {Sp : ℕ}
    (hc : HTCostX (P.n ((c + 1) / P0)) m₁ m₂ (P.M ((c + 1) / P0)) (P.fu ((c + 1) / P0)) Cb Cl Ce Sp)
    (Sp' C' : ℕ) (hSp : Sp ≤ Sp') (hCb : Cb ≤ (C' : ℝ)) (ω : P.St)
    (h : BadXI P ((c + 1) / P0) ω ∨ ∃ x, ω.sl ((c + 1) / P0) = .real x ∧ Reach P O ((c + 1) / P0) x ∧
      ¬ ((∀ e ∈ x.tb, e.2 < Sp') ∧ x.tb.length ≤ C')) :
    Doom P O (((if c + 1 = T then [Ev.ext ((c + 1) / P0)] else []) ++ envs (G.gd c)) ++
      restA P0 KL G T (c + 1)) ω := by
  have hX : 0 < (c + 1) / P0 := by
    simp only [due, decide_eq_true_eq] at hd
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd.2)) hP
  obtain ⟨l₁, l₂, he, hno⟩ := sched_bld G T hP hK hcT hd
  rw [he]
  rcases h with hb | ⟨x, hsl, hre, hov⟩
  · exact doom_badX P O hX l₁ l₂ hno ω hb
  · refine doom_bcost P O _ Cb Sp hX hc l₁ l₂ hno ω (Or.inr ⟨x, hsl, hre, ?_⟩)
    by_cases hl : x.tb.length ≤ C'
    · right
      by_contra hne
      exact hov ⟨fun e he => by
        by_contra h'
        exact hne ⟨e, he, by omega⟩, hl⟩
    · left
      have : (C' : ℝ) < (x.tb.length : ℝ) := by exact_mod_cast (by omega : C' < x.tb.length)
      linarith
end doomb
section xguard
variable (P : WPar w K m₁ m₂) (O : Oracle w)
theorem reach_costE {Cb Cl Ce : ℝ} {Sp : ℕ} (X : ℕ)
    (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp) (x : WSys.XSt w K m₁ m₂)
    (hx : Reach P O X x) (r3 : Regs w K) (mem3 : Mem w) (te : Trace)
    (h : some (r3, mem3, te) ∈ ((P.M X).run O (P.fu X) (setIn x.r extractCmd) x.mem).support) :
    (te.length : ℝ) ≤ Ce ∧ ∀ e ∈ te, e.2 < Sp := by
  obtain ⟨I, qs, r1, mem1, hb, h1, h2, hl⟩ := hx
  have hs : some (x.tb, x.S₁, x.S₂, x.h, readArr (P.n X) mem3, te) ∈
      (realWithX m₁ m₂ (P.M X) (P.fu X) O (advQ I qs) qs.length 1).support := by
    simp only [realWithX, PMF.mem_support_bind_iff]
    refine ⟨some (r1, mem1, x.tb), by simpa [advQ] using hb, ?_⟩
    dsimp only
    rw [← h1, ← h2]
    simp only [PMF.mem_support_bind_iff]
    refine ⟨some (x.r, x.mem, x.h), hl, ?_⟩
    simp only [PMF.support_map, Set.mem_image]
    exact ⟨some (r3, mem3, te), h, rfl⟩
  have := hc O (advQ I qs) qs.length 1 _ hs
  exact ⟨this.2.2.1, fun e he => this.2.2.2 e (List.mem_append_right _ he)⟩
end xguard
section xguardW
open Headline.WRelR3 Headline.Access Headline.Dict Headline.WIdeal
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
theorem hgE_of (c : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodR a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue ω x)
    (Sp' C' : ℕ → ℕ)
    (hcost : ∀ j < a.L, a.full c j = true → xe j = true → ∃ (Cb Cl Ce : ℝ) (Sp : ℕ),
      HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j)) (fu (bt b.KL (c / b.P0) j))
        Cb Cl Ce Sp ∧ Ce ≤ (C' j : ℝ) ∧ Sp ≤ Sp' j) :
    ∀ j < a.L, a.full c j = true → xe j = true →
      (∀ e ∈ ω.r.pend (bt b.KL (c / b.P0) j), e.2 < Sp' j) ∧
        (ω.r.pend (bt b.KL (c / b.P0) j)).length ≤ C' j := by
  intro j hj hf hx
  obtain ⟨xs, hRc, hRec, -⟩ := hG
  obtain ⟨rh, mh, t, ds, bh, hx0, -⟩ := hRc
  obtain ⟨⟨hsl0, -, r3, mem3, te, hd, -, hpe⟩, hSl⟩ := hRec j hj hf hx
  obtain ⟨y, hy, -, -, hre, -⟩ := hSl rh mh t ds bh hx0
  have hEL : EL a b c a.L xe (bt b.KL (c / b.P0) j) := ⟨j, hj, hf, hx, rfl⟩
  rw [rst_sl_in _ xs ω hEL] at hy
  cases hy
  obtain ⟨Cb, Cl, Ce, Sp, hc, hCe, hSp⟩ := hcost j hj hf hx
  have hsup : some (r3, mem3, te) ∈ ((M (bt b.KL (c / b.P0) j)).run O (fu (bt b.KL (c / b.P0) j))
      (setIn (xs (bt b.KL (c / b.P0) j)).r extractCmd) (xs (bt b.KL (c / b.P0) j)).mem).support := by
    rw [Tape.run_tape]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, hd⟩
  obtain ⟨h1, h2⟩ := reach_costE (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ hc _ hre r3 mem3 te hsup
  rw [hpe]
  refine ⟨fun e he => by have := h2 e he; omega, ?_⟩
  have : (te.length : ℝ) ≤ (C' j : ℝ) := le_trans h1 hCe
  exact_mod_cast this
end xguardW
section hvx
open Classical Headline.WRelR3 Headline.WRelR4 Headline.WRelR6 Headline.Access Headline.Rebuild Headline.WRelR5
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (hw : 990 < 2 ^ w) (fP : ℕ) (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) (c : ℕ)
  (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
  (hxf : ∀ j < a.L, p.xl (c + 1) j = true → a.full c j = true)
  (hxe : ∀ j < a.L, p.xl (c + 1) j = true →
    extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)])
  (hMe : ∀ j < a.L, p.xl (c + 1) j = true → M (bt b.KL (c / b.P0) j) = (cExt a p (c + 1) j).M)
  (hfue : ∀ j < a.L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j)
theorem xtp_dxL (j : ℕ) (hj : j < a.L) (hx : p.xl (c + 1) j = true)
    (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lvl (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c j)) :
    xtp a p O hw fP hlay fE hLw hcCE (c + 1) j hj hx
        (dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue j hj z) =
      tc (hMe j hj hx) (hfue j hj hx)
        (ztp Pb b A n M fu Tl Sim κ mU mν mG c (hfR j hj (hxf j hj hx)) (hxe j hj hx) z) := by
  unfold xtp dxL
  rw [dif_pos hx, cast_cast, cast_eq]
theorem hvX_dxN (xe : ℕ → Bool) (hxx : ∀ j < a.L, p.xl (c + 1) j = true → xe j = true) :
    ∀ (k : ℕ) (hk : k ≤ a.L)
      (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k))
      (j : ℕ) (hj : j < a.L) (hx : p.xl (c + 1) j = true), j < k →
      xtN a p O hw fP hlay fE hLw hcCE (c + 1) k
          (dxN a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue k hk z)
          j hj hx =
        tc (hMe j hj hx) (hfue j hj hx) (ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe k z (bt b.KL (c / b.P0) j))
  | 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, hk, z, j, hj, hx, hjk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hlt | rfl
    · rw [xtN_lt a p O hw fP hlay fE hLw hcCE (c + 1) k _ j hj hx hlt]
      have hC : ¬ UeC b c xe k (bt b.KL (c / b.P0) j) := by
        rintro ⟨hfk, -, hbt, -⟩
        have := bt_inj hfk (hfR j hj (hxf j hj hx)) hbt
        omega
      have hu : ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe (k + 1) z (bt b.KL (c / b.P0) j) =
          ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe k
            (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c k) z).1
            (bt b.KL (c / b.P0) j) := dif_neg hC
      rw [hu]
      exact hvX_dxN xe hxx k (by omega) _ j hj hx hlt
    · rw [xtN_eq a p O hw fP hlay fE hLw hcCE (c + 1) j _ hj hx]
      have hC : UeC b c xe j (bt b.KL (c / b.P0) j) :=
        ⟨hfR j hj (hxf j hj hx), hxx j hj hx, rfl, hxe j hj hx⟩
      rw [ueOf_pos Pb b A n M fu Tl Sim κ mU mν mG c xe j z hC]
      exact xtp_dxL a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue j hj hx _
end hvx
end Headline.WRelR9
end
section
set_option autoImplicit false
namespace Headline.WRelR12
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5 Headline.WRelR6 Headline.WRelR7 Headline.WRelR8 Headline.WRelR4 Headline.WAccF
variable {w : ℕ}
section glue
theorem glue_cpl {W Vt U1 Mw U2 E1 E2 Mc E3 : Type}
    (μ1 : PMF U1) (μm : PMF Mw) (μ2 : PMF U2) (ρ1 : PMF E1) (ρ2 : PMF E2) (νc : PMF Mc) (ρ3 : PMF E3)
    (J : U1 → Mw → U2 → W) (G : U1 → E1 → E2 → Mc → U2 → E3 → Vt)
    (Pg : E2 → U1 → Prop) (Q : E2 → U1 → Mw → Mc → Prop)
    (hM : ∀ e u, Pg e u → ∃ K : PMF (Mw × Mc), K.map Prod.fst = μm ∧ K.map Prod.snd = νc ∧
      ∀ q ∈ K.support, Q e u q.1 q.2) :
    ∃ κ : PMF (W × Vt),
      κ.map Prod.fst = μ1.bind (fun u1 => μm.bind fun m => μ2.map fun u2 => J u1 m u2) ∧
      κ.map Prod.snd = μ1.bind (fun u1 => ρ1.bind fun e1 => ρ2.bind fun e2 => νc.bind fun mc =>
        μ2.bind fun u2 => ρ3.map fun e3 => G u1 e1 e2 mc u2 e3) ∧
      ∀ q ∈ κ.support, ∃ u1 e1 e2 m mc u2 e3, q = (J u1 m u2, G u1 e1 e2 mc u2 e3) ∧
        u1 ∈ μ1.support ∧ m ∈ μm.support ∧ u2 ∈ μ2.support ∧ (Pg e2 u1 → Q e2 u1 m mc) := by
  classical
  let K : E2 → U1 → PMF (Mw × Mc) := fun e u =>
    if h : Pg e u then Classical.choose (hM e u h) else μm.bind fun m => νc.map fun c => (m, c)
  have hK1 : ∀ e u, (K e u).map Prod.fst = μm := by
    intro e u
    by_cases h : Pg e u
    · simp only [K, dif_pos h]; exact (Classical.choose_spec (hM e u h)).1
    · simp only [K, dif_neg h, PMF.map_bind, PMF.map_comp]
      conv_rhs => rw [← PMF.bind_pure μm]
      congr 1; funext m; exact PMF.map_const _ _
  have hK2 : ∀ e u, (K e u).map Prod.snd = νc := by
    intro e u
    by_cases h : Pg e u
    · simp only [K, dif_pos h]; exact (Classical.choose_spec (hM e u h)).2.1
    · simp only [K, dif_neg h, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [show PMF.map (fun x => x) νc = νc from PMF.map_id νc]
      exact PMF.bind_const _ _
  have hK3 : ∀ e u, Pg e u → ∀ q ∈ (K e u).support, Q e u q.1 q.2 := by
    intro e u h q hq
    simp only [K, dif_pos h] at hq
    exact (Classical.choose_spec (hM e u h)).2.2 q hq
  refine ⟨μ1.bind fun u1 => ρ1.bind fun e1 => ρ2.bind fun e2 => (K e2 u1).bind fun q =>
    μ2.bind fun u2 => ρ3.map fun e3 => (J u1 q.1 u2, G u1 e1 e2 q.2 u2 e3), ?_, ?_, ?_⟩
  · have hc : ∀ (u1 : U1) (m : Mw) (e1 : E1) (e2 : E2) (mc : Mc) (u2 : U2),
        (ρ3.map fun e3 => (J u1 m u2, G u1 e1 e2 mc u2 e3)).map Prod.fst = PMF.pure (J u1 m u2) := by
      intro u1 m e1 e2 mc u2
      rw [PMF.map_comp]; exact PMF.map_const _ _
    simp only [PMF.map_bind, hc]
    congr 1; funext u1
    have e : ∀ e2 : E2, ((K e2 u1).bind fun q => μ2.bind fun u2 => PMF.pure (J u1 q.1 u2)) =
        μm.bind fun m => μ2.map fun u2 => J u1 m u2 := by
      intro e2
      rw [← hK1 e2 u1, PMF.bind_map]; rfl
    simp only [e, PMF.bind_const]
  · have hc : ∀ (u1 : U1) (m : Mw) (e1 : E1) (e2 : E2) (mc : Mc) (u2 : U2),
        (ρ3.map fun e3 => (J u1 m u2, G u1 e1 e2 mc u2 e3)).map Prod.snd = ρ3.map fun e3 => G u1 e1 e2 mc u2 e3 := by
      intro u1 m e1 e2 mc u2
      rw [PMF.map_comp]; rfl
    simp only [PMF.map_bind, hc]
    congr 1; funext u1; congr 1; funext e1; congr 1; funext e2
    rw [← hK2 e2 u1, PMF.bind_map]; rfl
  · intro q hq
    simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
    obtain ⟨u1, hu1, e1, -, e2, -, q', hq', u2, hu2, e3, -, rfl⟩ := hq
    have hm : q'.1 ∈ μm.support := by
      rw [← hK1 e2 u1, PMF.support_map]; exact ⟨q', hq', rfl⟩
    exact ⟨u1, e1, e2, q'.1, q'.2, u2, e3, rfl, hu1, hm, hu2, fun h => hK3 e2 u1 h q' hq'⟩
theorem nest_eq {Ch S E1 E2 Dx Mc Bl Vc Vb : Type} (chain : PMF Ch) (emb : Ch → S) (s1 : PMF E1) (s2 : PMF E2)
    (dX : PMF Dx) (νc : PMF Mc) (bld : PMF Bl) (cC : PMF Vc) (sBl : PMF Vb) :
    cp (chain.map emb) (cp (PMF.pure ()) (cp (cp (PMF.pure ()) (cp s1 (cp (PMF.pure ()) (cp (PMF.pure ()) (cp s2 (cp (PMF.pure ()) (cp dX (cp (PMF.pure ()) (cp νc (cp (PMF.pure ()) (cp bld (cp cC (cp (PMF.pure ()) (cp (PMF.pure ()) (cp sBl (PMF.pure ())))))))))))))))) (PMF.pure ()))) =
    chain.bind fun ch => s1.bind fun e1 => s2.bind fun e2 => dX.bind fun dx => νc.bind fun mc =>
      bld.bind fun bl => cC.bind fun vc => sBl.map fun vb =>
        (emb ch, ((), (((), (e1, ((), ((), (e2, ((), (dx, ((), (mc, ((), (bl, (vc, ((), ((), (vb, ()))))))))))))))), ()))) := by
  simp only [cp, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.pure_map, PMF.bind_bind]
  rfl
theorem nu_eq {Ch Dx E1 E2 Mc Bl Vc Vb U1 U2 V : Type} (chain : PMF Ch) (dX : PMF Dx) (s1 : PMF E1) (s2 : PMF E2)
    (νc : PMF Mc) (bld : PMF Bl) (cC : PMF Vc) (sBl : PMF Vb) (μ1 : PMF U1) (μ2 : PMF U2)
    (φ : U1 → Ch × Dx) (hφ : μ1.map φ = cp chain dX) (ψ : U2 → Bl) (hψ : μ2.map ψ = bld)
    (Gt : Ch → E1 → E2 → Dx → Mc → Bl → Vc → Vb → V) :
    (chain.bind fun ch => s1.bind fun e1 => s2.bind fun e2 => dX.bind fun dx => νc.bind fun mc =>
      bld.bind fun bl => cC.bind fun vc => sBl.map fun vb => Gt ch e1 e2 dx mc bl vc vb) =
    μ1.bind fun u1 => s1.bind fun e1 => s2.bind fun e2 => νc.bind fun mc => μ2.bind fun u2 =>
      (cp cC sBl).map fun e3 => Gt (φ u1).1 e1 e2 (φ u1).2 mc (ψ u2) e3.1 e3.2 := by
  have h3 : ∀ (F : Vc → Vb → V), (cp cC sBl).map (fun e3 => F e3.1 e3.2) =
      cC.bind fun vc => sBl.map fun vb => F vc vb := by
    intro F; simp only [cp, PMF.map_bind, PMF.map_comp]; rfl
  have h2 : ∀ (G : Bl → PMF V), bld.bind G = μ2.bind fun u2 => G (ψ u2) := by
    intro G; rw [← hψ, PMF.bind_map]; rfl
  have h1 : ∀ (G : Ch × Dx → PMF V), (μ1.bind fun u1 => G (φ u1)) =
      chain.bind fun ch => dX.bind fun dx => G (ch, dx) := by
    intro G; show μ1.bind (G ∘ φ) = _
    rw [← PMF.bind_map, hφ]; unfold cp; rw [PMF.bind_bind]; congr 1; funext ch; rw [PMF.bind_map]; rfl
  have H1 := h1 (fun q => s1.bind fun e1 => s2.bind fun e2 => νc.bind fun mc => μ2.bind fun u2 =>
      (cp cC sBl).map fun e3 => Gt q.1 e1 e2 q.2 mc (ψ u2) e3.1 e3.2)
  refine Eq.trans ?_ H1.symm
  refine congrArg (PMF.bind chain) (funext fun ch => ?_)
  rw [PMF.bind_comm dX s1]
  refine congrArg (PMF.bind s1) (funext fun e1 => ?_)
  rw [PMF.bind_comm dX s2]
  refine congrArg (PMF.bind s2) (funext fun e2 => ?_)
  refine congrArg (PMF.bind dX) (funext fun dx => ?_)
  refine congrArg (PMF.bind νc) (funext fun mc => ?_)
  rw [h2]
  refine congrArg (PMF.bind μ2) (funext fun u2 => ?_)
  exact (h3 _).symm
end glue
section seg
variable {K m₁ m₂ : ℕ} (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem segJn_sp : ∀ (l₁ : List (Ev P.Lab)) {l₂ : List (Ev P.Lab)} (z : segU P (l₁ ++ l₂)),
    segJn P l₁ (segSp P l₁ z).1 (segSp P l₁ z).2 = z
  | [], _, _ => rfl
  | _ :: l₁, _, z => by
    show (z.1, segJn P l₁ (segSp P l₁ z.2).1 (segSp P l₁ z.2).2) = z
    rw [segJn_sp l₁ z.2]; rfl
theorem segg_jn (l₁ l₂ : List (Ev P.Lab)) (ω : P.St) (z₁ : segU P l₁) (z₂ : segU P l₂) :
    segg P k O (l₁ ++ l₂) ω (segJn P l₁ z₁ z₂) = segg P k O l₂ (segg P k O l₁ ω z₁) z₂ := by
  rw [segg_sp, segSp_jn]
theorem segν_app (l₁ l₂ : List (Ev P.Lab)) :
    segν P (l₁ ++ l₂) = (segν P l₁).bind fun a => (segν P l₂).map fun b => segJn P l₁ a b := by
  have h := congrArg (PMF.map fun q : segU P l₁ × segU P l₂ => segJn P l₁ q.1 q.2) (segν_sp P l₁ l₂)
  rw [PMF.map_comp] at h
  have e : ((fun q : segU P l₁ × segU P l₂ => segJn P l₁ q.1 q.2) ∘ segSp P l₁) = id :=
    funext fun z => segJn_sp P l₁ z
  rw [e, PMF.map_id] at h
  rw [h, PMF.map_bind]
  congr 1; funext a
  rw [PMF.map_comp]; rfl
end seg
section claw
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (c : ℕ) (H : AHyp a c) (Hr : RHyp a p (c + 1)) (hd : a.due (c + 1) = true) (HL : RLay a p (c + 1))
theorem accS_ν :
    (pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII).ν =
      (chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).ν.map
        (embS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII) := by
  have e : (pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII).ν =
      cp (PMF.pure ()) (cp (PMF.pure ()) (cp (PMF.pure ()) (cp (PMF.pure ())
        (cp (cp (chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).ν (PMF.pure ()))
          (cp (PMF.pure ()) (cp (PMF.pure ()) (PMF.pure ()))))))) := rfl
  rw [e]
  simp only [cp_pure_left, cp_pure_right, PMF.map_comp, PMF.pure_map]
  rfl
theorem accR_ν_binds :
    (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hd HL).ν =
      (chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).ν.bind fun ch =>
      (pfD_sXl a p O Hr.hw fP hdis (c + 1) Hr.hnX Hr.hCX HL.xo).ν.bind fun e1 =>
      (pfD_sCA a p O Hr.hw fP (c + 1) Hr.hA HL.gA).ν.bind fun e2 =>
      (Headline.WRelR2.dX a p O fP fE hlay (c + 1) Hr).ν.bind fun dx =>
      (pfD_sCB a p O Hr.hw fP (c + 1) Hr.hB HL.gB).ν.bind fun mc =>
      (pfD_sBld a p O Hr.hw fP fB (c + 1) Hr.hcCB HL.tj).ν.bind fun bl =>
      (pfD_sCC a p O Hr.hw fP (c + 1) Hr.hC HL.gC).ν.bind fun vc =>
      (pfD_sBl a p O Hr.hw fP hdis (c + 1) Hr.hnB Hr.hCB HL.sr).ν.map fun vb =>
        (embS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII ch,
          ((), (((), (e1, ((), ((), (e2, ((), (dx, ((), (mc, ((), (bl, (vc, ((), ((), (vb, ()))))))))))))))), ()))) := by
  have e : (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hd HL).ν =
      cp (pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII).ν (cp (PMF.pure ()) (cp (cp (PMF.pure ()) (cp (pfD_sXl a p O Hr.hw fP hdis (c + 1) Hr.hnX Hr.hCX HL.xo).ν (cp (PMF.pure ()) (cp (PMF.pure ()) (cp (pfD_sCA a p O Hr.hw fP (c + 1) Hr.hA HL.gA).ν (cp (PMF.pure ()) (cp (Headline.WRelR2.dX a p O fP fE hlay (c + 1) Hr).ν (cp (PMF.pure ()) (cp (pfD_sCB a p O Hr.hw fP (c + 1) Hr.hB HL.gB).ν (cp (PMF.pure ()) (cp (pfD_sBld a p O Hr.hw fP fB (c + 1) Hr.hcCB HL.tj).ν (cp (pfD_sCC a p O Hr.hw fP (c + 1) Hr.hC HL.gC).ν (cp (PMF.pure ()) (cp (PMF.pure ()) (cp (pfD_sBl a p O Hr.hw fP hdis (c + 1) Hr.hnB Hr.hCB HL.sr).ν (PMF.pure ())))))))))))))))) (PMF.pure ()))) := rfl
  rw [e, accS_ν a p O fP fC hdis hlay c H]
  exact nest_eq _ _ _ _ _ _ _ _ _
theorem prog_split (ch : (chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).V)
    (e1 : (pfD_sXl a p O Hr.hw fP hdis (c + 1) Hr.hnX Hr.hCX HL.xo).V)
    (e2 : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (dx : (Headline.WRelR2.dX a p O fP fE hlay (c + 1) Hr).V)
    (mc : OblivCircuit.Circuit.Tape (p.cB (c + 1))) (bl : (pfD_sBld a p O Hr.hw fP fB (c + 1) Hr.hcCB HL.tj).V)
    (vc : OblivCircuit.Circuit.Tape (p.cC (c + 1))) (vb : (pfD_sBl a p O Hr.hw fP hdis (c + 1) Hr.hnB Hr.hCB HL.sr).V) :
    (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hd HL).prog
        (embS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII ch,
          ((), (((), (e1, ((), ((), (e2, ((), (dx, ((), (mc, ((), (bl, (vc, ((), ((), (vb, ()))))))))))))))), ()))) =
      preA (withR a p) c ++ ((chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).prog ch ++
        (postBR (withR a p) c ++ (p1020 (withR a p) p O Hr.hw fP hlay fE Hr.hLw Hr.hcCE (c + 1) e2 dx mc ++
          ([PIns.up (pcU O (cBld (withR a p) p (c + 1)) (fB (p.tj (c + 1))) preB (postB (withR a p) p (c + 1)) bl)] ++
            tailProg (withR a p) p (c + 1) vc)))) := by
  have e0 : (pfD_accR a p O fP fB fE fC hdis hlay c H Hr hd HL).prog
        (embS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII ch,
          ((), (((), (e1, ((), ((), (e2, ((), (dx, ((), (mc, ((), (bl, (vc, ((), ((), (vb, ()))))))))))))))), ()))) =
      ((pfD_accS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII).prog
          (embS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII ch) ++
        (pfD_sReb (withR a p) O H.hw fP (c + 1) hd).prog ()) ++
      ((pfD_rbS a p O fP fB fE hdis hlay (c + 1) Hr HL).prog
          ((), (e1, ((), ((), (e2, ((), (dx, ((), (mc, ((), (bl, (vc, ((), ((), (vb, ()))))))))))))))) ++
        (pfD_sAns (withR a p) O H.hw fP (c + 1)).prog ()) := by
    rw [List.append_assoc]; rfl
  refine e0.trans ?_
  refine (congrArg₂ (· ++ ·)
    (accS_sReb_prog (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII ch hd)
    (congrArg (· ++ (pfD_sAns (withR a p) O H.hw fP (c + 1)).prog ())
      (rbS_prog_1020 a p O fP fB fE hdis hlay (c + 1) Hr HL
        ((), (e1, ((), ((), (e2, ((), (dx, ((), (mc, ((), (bl, (vc, ((), ((), (vb, ())))))))))))))))))).trans ?_
  simp only [List.append_assoc, sBl_prog]
  rfl
end claw
section xtnw
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c' : ℕ)
theorem xtN_wR : ∀ (k : ℕ) (v : (dXc a p O hw fP hlay fE hLw hcCE c' k).V) (j : ℕ) (hj : j < a.L) (hx : p.xl c' j = true),
    xtN (withR a p) p O hw fP hlay fE hLw hcCE c' k v j hj hx = xtN a p O hw fP hlay fE hLw hcCE c' k v j hj hx
  | 0, _, _, _, _ => rfl
  | k + 1, v, j, hj, hx => by
    simp only [xtN]
    split_ifs with h
    · subst h; rfl
    · exact xtN_wR k v.1 j hj hx
end xtnw
section main
open Classical
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon (withR a p) p m₁ m₂) (Pb : WOL.Pub w) (b : BP)
  (O : Oracle w) {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (fP : ℕ) (fB fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (HLy : ∀ c, a.due c = true → RLay a p c)
theorem acc_split (c : ℕ) (hd : due b.P0 (c + 1) = true) (hKL : b.KL = a.L) :
    acc b.P0 b.KL WOL.glue b.T c =
      (Ev.env (WOL.WLab.ga c) :: (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L ++ [Ev.env (WOL.WLab.gb c)])) ++
        (Ev.env (WOL.WLab.gc c) :: Ev.mrg ((c + 1) / b.P0) :: Ev.bld ((c + 1) / b.P0) ::
          ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)])) := by
  rw [Headline.WRelR2.acc_due WOL.glue b.T hd, show lks (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c =
    lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L from (lks_eq _ _ _ _ c).trans (congrArg _ hKL)]
  simp only [envs, WOL.glue, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
    List.singleton_append]
theorem segν_env_mrg (g : WOL.WLab) (X : ℕ) (L' : List (Ev WOL.WLab)) :
    segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env g :: Ev.mrg X :: L') =
      (mν X).bind fun m => (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) L').map fun v => ((), (m, v)) := by
  show (PMF.pure ()).bind (fun u => ((mν X).bind fun m =>
    (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) L').map fun v => (m, v)).map fun v => (u, v)) = _
  rw [PMF.pure_bind, PMF.map_bind]
  congr 1; funext m
  rw [PMF.map_comp]; rfl
theorem segν_split (l₁ post : List (Ev WOL.WLab)) (g : WOL.WLab) (X : ℕ) (L : List (Ev WOL.WLab))
    (e : L = l₁ ++ (Ev.env g :: Ev.mrg X :: Ev.bld X :: post)) :
    segν (WPW Pb A n M fu Tl Sim κ mU mν mG) L =
      (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) l₁).bind fun u1 => (mν X).bind fun m =>
        (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.bld X :: post)).map fun u2 =>
          segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) e.symm
            (segJn (WPW Pb A n M fu Tl Sim κ mU mν mG) l₁ u1 ((), (m, u2))) := by
  refine (segν_cast (WPW Pb A n M fu Tl Sim κ mU mν mG) e.symm).trans ?_
  refine (congrArg (PMF.map _) (segν_app (WPW Pb A n M fu Tl Sim κ mU mν mG) l₁
    (Ev.env g :: Ev.mrg X :: Ev.bld X :: post))).trans ?_
  refine (PMF.map_bind _ _ _).trans ?_
  congr 1; funext u1
  refine (PMF.map_comp _ _ _).trans ?_
  refine (congrArg (fun q => PMF.map _ q) (segν_env_mrg Pb A n M fu Tl Sim κ mU mν mG g X (Ev.bld X :: post))).trans ?_
  refine (PMF.map_bind _ _ _).trans ?_
  congr 1; funext m
  exact PMF.map_comp _ _ _
theorem segg_split (l₁ post : List (Ev WOL.WLab)) (c X : ℕ) (L : List (Ev WOL.WLab))
    (e : L = l₁ ++ (Ev.env (WOL.WLab.gc c) :: Ev.mrg X :: Ev.bld X :: post))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (u1 : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) l₁)
    (m : mU X) (u2 : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.bld X :: post)) :
    segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O L ω
        (segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) e.symm
          (segJn (WPW Pb A n M fu Tl Sim κ mU mν mG) l₁ u1 ((), (m, u2)))) =
      segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O post
        (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.bld X)
          (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.mrg X)
            (let ω' := segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O l₁ ω u1
             { ω' with r := WOL.stC Pb c ω'.r }) m) u2.1) u2.2 := by
  refine (segg_cast (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O e.symm ω _).trans ?_
  refine (segg_jn (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O l₁ _ ω u1 _).trans ?_
  rfl
theorem segg_pre (c : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (u1 : segU (WPW Pb A n M fu Tl Sim κ mU mν mG)
      (Ev.env (WOL.WLab.ga c) :: (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L ++ [Ev.env (WOL.WLab.gb c)]))) :
    segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O
        (Ev.env (WOL.WLab.ga c) :: (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L ++ [Ev.env (WOL.WLab.gb c)])) ω u1 =
      let ω1 := segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L)
        { ω with r := WOL.stA Pb A c ω.r }
        (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1
      { ω1 with r := WOL.stB Pb c ω1.r } := by
  show segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L ++ [Ev.env (WOL.WLab.gb c)])
    { ω with r := WOL.stA Pb A c ω.r } u1.2 = _
  exact (segg_sp (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L)
    [Ev.env (WOL.WLab.gb c)] _ u1.2).trans rfl
theorem law_pre (hw : 990 < 2 ^ w) (hLw : a.L < 2 ^ w) (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
    (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c : ℕ)
    (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
    (hM : ∀ j < a.L, a.full c j = true → M (bt b.KL (c / b.P0) j) = a.Mc c j)
    (hfu : ∀ j < a.L, a.full c j = true → fu (bt b.KL (c / b.P0) j) = fC j)
    (hxf : ∀ j < a.L, p.xl (c + 1) j = true → a.full c j = true)
    (hxe : ∀ j < a.L, p.xl (c + 1) j = true →
      extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)])
    (hMe : ∀ j < a.L, p.xl (c + 1) j = true → M (bt b.KL (c / b.P0) j) = (cExt a p (c + 1) j).M)
    (hfue : ∀ j < a.L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j) :
    (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.ga c) :: (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L ++ [Ev.env (WOL.WLab.gb c)]))).map (fun u1 =>
        (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu a.L le_rfl
          (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1,
         dxN a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue a.L le_rfl
          (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1)) =
      cp (chainD (withR a p) O hw fP fC hLw hcC c hlay a.L).ν (dXn a p O hw fP fE hLw hcCE hlay c a.L).ν := by
  have e1 : segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.ga c) :: (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L ++ [Ev.env (WOL.WLab.gb c)])) = (PMF.pure ()).bind fun u => (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])).map fun v => (u, v) :=
    rfl
  have e2 := segν_sp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) [Ev.env (WOL.WLab.gb c)]
  have e4 := lvLaw a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC fE hLw hcC hcCE hlay c hfR hM hfu hxf hxe hMe hfue
    a.L le_rfl
  refine (congrArg (PMF.map _) e1).trans ?_
  refine (congrArg (PMF.map _) (PMF.pure_bind _ _)).trans ?_
  refine (PMF.map_comp _ _ _).trans ?_
  refine Eq.trans ?_ e4
  show PMF.map ((fun q : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) × segU (WPW Pb A n M fu Tl Sim κ mU mν mG) [Ev.env (WOL.WLab.gb c)] =>
    (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu a.L le_rfl q.1,
     dxN a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue a.L le_rfl q.1)) ∘
      segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L)) (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) = _
  refine (PMF.map_comp (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L)) _ _).symm.trans ?_
  refine (congrArg (PMF.map (fun q : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) × segU (WPW Pb A n M fu Tl Sim κ mU mν mG) [Ev.env (WOL.WLab.gb c)] =>
    (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG hw fP fC hLw hcC hlay c hfR hM hfu a.L le_rfl q.1,
     dxN a p Pb b O A n M fu Tl Sim κ mU mν mG hw fP fE hLw hcCE hlay c hfR hxf hxe hMe hfue a.L le_rfl q.1))) e2).trans ?_
  refine Eq.trans ?_ (congrArg (PMF.map _) (Headline.WRelR2.cp_map_fst (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L)) (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) [Ev.env (WOL.WLab.gb c)])))
  rw [PMF.map_comp]
  rfl
theorem law_bld (c X : ℕ) (post : List (Ev WOL.WLab)) (hMB : M X = (cBld (withR a p) p (c + 1)).M)
    (hfuB : fu X = fB (p.tj (c + 1))) :
    (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.bld X :: post)).map (fun u2 => tc hMB hfuB u2.1.2) =
      PMF.uniformOfFintype (Fin (fB (p.tj (c + 1))) → Tape.Coin (cBld (withR a p) p (c + 1)).M) := by
  show ((evν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.bld X)).bind fun u => (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) post).map fun v => (u, v)).map _ = _
  rw [PMF.map_bind]
  have e : ∀ u : evU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.bld X), ((segν (WPW Pb A n M fu Tl Sim κ mU mν mG) post).map fun v => (u, v)).map (fun u2 => tc hMB hfuB u2.1.2) =
      PMF.pure (tc hMB hfuB u.2) := fun u => by
    rw [PMF.map_comp]; exact PMF.map_const (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) post) (tc hMB hfuB u.2)
  simp only [e]
  show ((Sim X (Tl X)).bind fun L => (PMF.uniformOfFintype (Fin (fu X) → Tape.Coin (M X))).map fun t => (L, t)).bind
    (fun u => PMF.pure (tc hMB hfuB u.2)) = _
  rw [PMF.bind_bind]
  have e' : ∀ L : List Trace, ((PMF.uniformOfFintype (Fin (fu X) → Tape.Coin (M X))).map fun t => (L, t)).bind
      (fun u => PMF.pure (tc hMB hfuB u.2)) =
      PMF.uniformOfFintype (Fin (fB (p.tj (c + 1))) → Tape.Coin (cBld (withR a p) p (c + 1)).M) := fun L => by
    rw [PMF.bind_map]
    exact map_tc hMB hfuB
  simp only [e', PMF.bind_const]
theorem restA_succ {Lab : Type} (P0 K : ℕ) (G : Glue Lab) (T : ℕ) {c : ℕ} (hc : c < T) :
    restA P0 K G T c = acc P0 K G T c ++ restA P0 K G T (c + 1) := by
  simp only [restA]
  rw [show T - c = (T - (c + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
theorem cstep_cons_app (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace) (u : PIns (MS w) w) (l₁ l₂ : List (PIns (MS w) w))
    (x : CSt w NP) : cstep NP hNP S (u :: (l₁ ++ l₂)) x = cstep NP hNP S l₂ (cstep NP hNP S (u :: l₁) x) := by
  rw [← List.cons_append, cstep_append]
theorem SegSim.of_coupling' {K m₁ m₂ : ℕ} (P : WPar w K m₁ m₂) (O : Oracle w) (NP : ℕ) (hNP : 0 < NP)
    (S : ℕ → Trace) {V U : Type} (lw : List (Ev P.Lab)) (ν : PMF V) (prog : V → List (PIns (MS w) w))
    (R R' : P.St → CSt w NP → Prop) (μ : PMF U) (fw : P.St → U → P.St)
    (hlaw : ∀ ω x, R ω x → ¬ Bad P ω → runF P 0 O lw ω = μ.map (fw ω))
    (hκ : ∀ ω x, R ω x → ¬ Bad P ω → ∃ κ : PMF (U × V), κ.map Prod.fst = μ ∧ κ.map Prod.snd = ν ∧
      ∀ q ∈ κ.support, Bad P (fw ω q.1) ∨ R' (fw ω q.1) (cstep NP hNP S (prog q.2) x)) :
    SegSim P O NP hNP S lw ν prog R R' := by
  intro ω x hR hb β γ f g b c hfg hbad
  obtain ⟨κ, hμ, hν, hrel⟩ := hκ ω x hR hb
  rw [hlaw ω x hR hb, PMF.bind_map]
  refine bind_le_of_coupling μ ν κ hμ hν _ _ b c fun q hq => ?_
  rcases hrel q hq with h1 | h1
  · simp only [Function.comp]; rw [hbad _ h1]; exact zero_le
  · by_cases h2 : Bad P (fw ω q.1)
    · simp only [Function.comp]; rw [hbad _ h2]; exact zero_le
    · exact hfg _ _ h1 h2
theorem cstep_six (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace) (u : PIns (MS w) w)
    (l1 l2 l3 l4 l5 l6 : List (PIns (CS w) w)) (t : List (PIns (MS w) w)) (x : CSt w NP) :
    cstep NP hNP S (u :: ((l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ l6))))).map liftH ++ t)) x =
      cstep NP hNP S (l6.map liftH ++ t) (cstep NP hNP S (l5.map liftH) (cstep NP hNP S (l4.map liftH)
        (cstep NP hNP S (l3.map liftH) (cstep NP hNP S (l2.map liftH) (cstep NP hNP S (u :: l1.map liftH) x))))) := by
  simp only [List.map_append, List.append_assoc]
  rw [cstep_cons_app, cstep_append, cstep_append, cstep_append, cstep_append]
theorem segg_supp_EE (l : List (Ev WOL.WLab)) (hl : ∀ e ∈ l, e.tok 0)
    (hev : ∀ e ∈ l, (∃ g, e = Ev.env g) ∨ ∃ i, e = Ev.ext i) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (z : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) l) :
    segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O l ω z ∈ (runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O l ω).support := by
  refine Headline.WRelR4.segg_supp (WPW Pb A n M fu Tl Sim κ mU mν mG) O l hl ω z (Headline.WRelR4.segν_full (WPW Pb A n M fu Tl Sim κ mU mν mG) l (fun e he u => ?_) z)
  rcases hev e he with ⟨g, rfl⟩ | ⟨i, rfl⟩
  · show u ∈ (PMF.pure ()).support
    rw [PMF.support_pure]
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim (α := Unit) _ _)
  · exact PMF.mem_support_uniformOfFintype _
theorem post_ev (c : ℕ) : ∀ e ∈ ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]), (∃ g, e = Ev.env g) ∨ ∃ i, e = Ev.ext i := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · split at h
    · simp only [List.mem_singleton] at h; exact Or.inr ⟨_, h⟩
    · simp at h
  · simp only [List.mem_singleton] at h; exact Or.inl ⟨_, h⟩
theorem post_rel (c : ℕ) (hne : ∀ j < a.L, a.full c j = true → bt b.KL (c / b.P0) j ≠ (c + 1) / b.P0)
    (vC : OblivCircuit.Circuit.Tape (p.cC (c + 1))) (HD : HypD (withR a p) p R Pb b n c vC)
    (htokE : ∀ e ∈ [Ev.env (WOL.WLab.gd c)], Ev.tok 0 e)
    (E : List (Ev WOL.WLab)) (hE : (if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) = E)
    (Wb : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x4 : CSt w a.NP) (hG : GoodQ (withR a p) p R Pb b O A n M fu Tl Sim κ mU mν mG c Wb x4)
    (v : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (E ++ [Ev.env (WOL.WLab.gd c)])) :
    Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (E ++ [Ev.env (WOL.WLab.gd c)]) Wb v) ∨
      GoodB (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O (c + 1) (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (E ++ [Ev.env (WOL.WLab.gd c)]) Wb v)
        (cstep a.NP a.hNP (fun k => b.L.getD k []) ((tailProg (withR a p) p (c + 1) vC).map liftH ++ [PIns.up (endU c)]) x4) := by
  by_cases hT : c + 1 = b.T
  · rw [if_pos hT] at hE; subst hE
    rcases Headline.WRelR8.goodQ_ext (withR a p) p R Pb b O A n M fu Tl Sim κ mU mν mG c hT hne Wb x4 hG v.1 with hb | hq
    · left
      exact bad_runF (WPW Pb A n M fu Tl Sim κ mU mν mG) O [Ev.env (WOL.WLab.gd c)] _ hb _
        (segg_supp_EE Pb O A n M fu Tl Sim κ mU mν mG _ htokE
          (fun e he => Or.inl ⟨_, List.mem_singleton.1 he⟩) _ v.2)
    · right; exact Headline.WRelR8.gd_rel (withR a p) p R Pb b O A n M fu Tl Sim κ mU mν mG c vC HD _ x4 hq
  · rw [if_neg hT] at hE; subst hE
    right; exact Headline.WRelR8.gd_rel (withR a p) p R Pb b O A n M fu Tl Sim κ mU mν mG c vC HD Wb x4 hG
theorem stepRel_rebW (c : ℕ) (hAR : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)))
    (hd : a.due (c + 1) = true) (hcT : c < b.T) (hKL : b.KL = a.L) (hP0 : 0 < b.P0) (hKpos : 0 < b.KL)
    (hdW : due b.P0 (c + 1) = true)
    (nbB : ℕ) (HA : HypA (withR a p) Pb b (NL := NL) c nbB) (HC : HypCR (withR a p) Pb b c)
    (hL8 : 8 * a.L ≤ 2 ^ w)
    (xe : ℕ → Bool) (hxe : ∀ j, xe j = p.xl (c + 1) j)
    (HLv : ∀ j < a.L, LevR (m₁ := m₁) (m₂ := m₂) (withR a p) Pb b n M fu c j xe)
    (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
    (hM : ∀ j < a.L, a.full c j = true → M (bt b.KL (c / b.P0) j) = a.Mc c j)
    (hfu : ∀ j < a.L, a.full c j = true → fu (bt b.KL (c / b.P0) j) = fC j)
    (hxf : ∀ j < (withR a p).L, p.xl (c + 1) j = true → (withR a p).full c j = true)
    (hMe : ∀ j < (withR a p).L, p.xl (c + 1) j = true →
      M (bt b.KL (c / b.P0) j) = (cExt (withR a p) p (c + 1) j).M)
    (hfue : ∀ j < (withR a p).L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j)
    (hbt : ∀ j j', j < (withR a p).L → j' < (withR a p).L → (withR a p).full c j = true →
      (withR a p).full c j' = true → bt b.KL (c / b.P0) j = bt b.KL (c / b.P0) j' → j = j')
    (hcostE : ∀ j < (withR a p).L, (withR a p).full c j = true → xe j = true →
      ∃ (Cb Cl Ce : ℝ) (Sp : ℕ), OblivHT2.HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j))
        (fu (bt b.KL (c / b.P0) j)) Cb Cl Ce Sp ∧ Ce ≤ (p.cCE j : ℝ) ∧ Sp ≤ (withR a p).cSp j)
    (hAx : ∀ l < p.nX, p.xa0 + 0 + l < (withR a p).NP)
    (hgk : gokT (withR a p).SpP (p.CX (c + 1)) (sumLen b.L (b.ipF c + Dict.cnt ((withR a p).pL c) +
        Dict.cnt ((withR a p).pI c)))
      ((List.range p.nX).map fun l => b.L.getD (b.ipF c + Dict.cnt ((withR a p).pL c) +
        Dict.cnt ((withR a p).pI c) + l) []) = true)
    (hnA : Pb.nA c = p.nX) (htrA : Pb.trA c = WRelQ.trAg (withR a p) p c)
    (hsrc : Pb.srcs c = (WRelQ.xlv (withR a p) p (c + 1)).map fun j => bt b.KL (c / b.P0) j)
    (hfX : ∀ j < (withR a p).L, p.xl (c + 1) j = true → ∀ y, (withR a p).csb j ≤ y →
      y < (withR a p).cbase j + (withR a p).cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < (withR a p).sbP ∨ (withR a p).sbP + 990 ≤ y) ∧
      ∀ (t : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (m : Mem w), OblivCircuit.Circuit.run (p.cA (c + 1)) t m y = m y)
    (hfS : ∀ j < (withR a p).L, (withR a p).full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) →
      ∀ y, (withR a p).csb j ≤ y → y < (withR a p).cbase j + (withR a p).cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < (withR a p).sbP ∨ (withR a p).sbP + 990 ≤ y) ∧
      (∀ (t : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (m : Mem w),
        OblivCircuit.Circuit.run (p.cA (c + 1)) t m y = m y) ∧
      (∀ (t : OblivCircuit.Circuit.Tape (p.cB (c + 1))) (m : Mem w),
        OblivCircuit.Circuit.run (p.cB (c + 1)) t m y = m y))
    (hImg : ∀ (mL : Mem w) (V : List (Ent w)) (rr : Regs w 1021) (m : Mem w),
      Rep mL b.lv (b.cDf c + 1) b.bB (b.nEf c) (V ++ arr mL b.bB (b.nEf c)) → (∀ e ∈ V, tagSt (e 1) = 0) →
      arr (svMem (withR a p).sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990) (p.xout + R.xB) (R.nEo (c + 1)) =
          arr mL b.bB (b.nEf c) ∧
        ∀ k, (vImg (withR a p) p R (c + 1) (svMem (withR a p).sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990)).find? (fk k) =
          (V ++ arr mL b.bB (b.nEf c)).find? (fk k))
    (hD2 : ∀ (vB : OblivCircuit.Circuit.Tape (p.cB (c + 1))) (m : Mem w) (mem3 : ℕ → Mem w),
      arr (OblivCircuit.Circuit.run (p.cB (c + 1)) vB (mrgN (withR a p) p (c + 1) m mem3 (withR a p).L)) R.d2 (R.n2 (c + 1)) =
        arr m R.d2 (R.n2 (c + 1)))
    (HB : HypB (withR a p) p R Pb b c)
    (hMB : M ((c + 1) / b.P0) = (cBld (withR a p) p (c + 1)).M) (hfuB : fu ((c + 1) / b.P0) = fB (p.tj (c + 1)))
    (hcB : ∃ (Cb Cl Ce : ℝ) (Sp : ℕ), OblivHT2.HTCostX (n ((c + 1) / b.P0)) m₁ m₂ (M ((c + 1) / b.P0))
      (fu ((c + 1) / b.P0)) Cb Cl Ce Sp ∧ Sp ≤ (withR a p).cSp (p.tj (c + 1)) ∧ Cb ≤ (p.cCB (p.tj (c + 1)) : ℝ))
    (HD : ∀ v, HypD (withR a p) p R Pb b n c v)
    (hMrg : MrgHyp (withR a p) p Pb b O A n M fu Tl Sim κ mU mν mG (hAR.2 hd).hw fP hlay fE (hAR.2 hd).hLw
      (hAR.2 hd).hcCE c hMe hfue) :
    StepRel (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (νAcc a p fP fB fE fC hdis hlay HLy O)
      (progAcc a p fP fB fE fC hdis hlay HLy O) A (fun k => b.L.getD k []) (acc b.P0 b.KL WOL.glue b.T)
      (RelA (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue) c := by
  apply stepRel_of_seg
  refine accFam_dataR a p fP fB fE fC hdis hlay HLy O c
    (fun V ν prog => SegSim (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k []) (acc b.P0 b.KL WOL.glue b.T c) ν
      (fun v => PIns.up (reqU A) :: ((prog v).map liftH ++ [PIns.up (endU c)]))
      (RelA (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue c)
      (RelA (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue (c + 1))) hAR hd ?_
  have H := hAR.1
  have Hr := hAR.2 hd
  have HL := HLy (c + 1) hd
  have hacc := acc_split a b c hdW hKL
  have htok : ∀ e ∈ acc b.P0 b.KL WOL.glue b.T c, e.tok 0 := Headline.WRelR2.acc_tok WOL.glue b.T hP0 c
  have htokR : ∀ e ∈ (Ev.env (WOL.WLab.gc c) :: Ev.mrg ((c + 1) / b.P0) :: Ev.bld ((c + 1) / b.P0) :: ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)])), e.tok 0 :=
    fun e he => htok e (hacc ▸ List.mem_append_right _ he)
  have htokP : ∀ e ∈ ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]), e.tok 0 :=
    fun e he => htokR e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
  have hxL : ∀ j, fullR b.KL (c / b.P0) j = true → j < a.L := fun j hf => by
    by_contra h; rw [fullR_ge b.KL hKpos _ j (by omega)] at hf; exact Bool.false_ne_true hf
  have hfull : ∀ j < a.L, fullR b.KL (c / b.P0) j = true → a.full c j = true := fun j hj hf => by
    by_contra h
    have h' : a.full c j = false := Bool.eq_false_iff.mpr h
    rw [(HLv j hj).emp h'] at hf; exact Bool.false_ne_true hf
  have hex : ∀ j, fullR b.KL (c / b.P0) j = true → xe j = true →
      extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)] :=
    fun j hf hx => by rw [(HLv j (hxL j hf)).ext (hfull j (hxL j hf) hf), if_pos (Or.inr hx)]
  have hxeI : ∀ j < a.L, p.xl (c + 1) j = true →
      extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) = [Ev.ext (bt b.KL (c / b.P0) j)] :=
    fun j hj hx => hex j (hfR j hj (hxf j hj hx)) (by rw [hxe]; exact hx)
  intro ω₀ x₀ hR₀ hb₀
  refine SegSim.or_doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k [])
    (acc b.P0 b.KL WOL.glue b.T c) (restA b.P0 b.KL WOL.glue b.T (c + 1)) _ _
    (GoodB (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O c) _ ?_ (fun _ _ h => Or.inl h) ω₀ x₀ ?_ hb₀
  rotate_left
  · rcases hR₀ with h | h
    · left; erw [← restA_succ b.P0 b.KL WOL.glue b.T hcT]; exact h
    · exact Or.inr h
  refine SegSim.of_coupling' (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (fun k => b.L.getD k []) (acc b.P0 b.KL WOL.glue b.T c) _ _ _ _
    (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (acc b.P0 b.KL WOL.glue b.T c)) (fun ω z => segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (acc b.P0 b.KL WOL.glue b.T c) ω z)
    (fun ω _ _ _ => runF_tape (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O _ htok ω) ?_
  intro ω x hR hb
  obtain ⟨κc, h1, h2, h3⟩ := glue_cpl (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)]))) (mν ((c + 1) / b.P0)) (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.bld ((c + 1) / b.P0) :: ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)])))
    (pfD_sXl a p O Hr.hw fP hdis (c + 1) Hr.hnX Hr.hCX HL.xo).ν (pfD_sCA a p O Hr.hw fP (c + 1) Hr.hA HL.gA).ν (pfD_sCB a p O Hr.hw fP (c + 1) Hr.hB HL.gB).ν (cp (pfD_sCC a p O Hr.hw fP (c + 1) Hr.hC HL.gC).ν (pfD_sBl a p O Hr.hw fP hdis (c + 1) Hr.hnB Hr.hCB HL.sr).ν)
    (fun (u1 : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)]))) (m : mU ((c + 1) / b.P0)) (u2 : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.bld ((c + 1) / b.P0) :: ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]))) => segCast (WPW Pb A n M fu Tl Sim κ mU mν mG) hacc.symm (segJn (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) u1 ((), (m, u2))))
    (fun (u1 : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)]))) (e1 : (pfD_sXl a p O Hr.hw fP hdis (c + 1) Hr.hnX Hr.hCX HL.xo).V) (e2 : (OblivCircuit.Circuit.Tape (p.cA (c + 1)))) (mc : (OblivCircuit.Circuit.Tape (p.cB (c + 1)))) (u2 : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.bld ((c + 1) / b.P0) :: ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]))) (e3 : (pfD_sCC a p O Hr.hw fP (c + 1) Hr.hC HL.gC).V × (pfD_sBl a p O Hr.hw fP hdis (c + 1) Hr.hnB Hr.hCB HL.sr).V) =>
      (((embS (withR a p) O H.hw fP fC H.hLw H.hcC c hdis hlay H.hc H.hCP H.hlL H.hlI H.hIL H.hII (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1)), ((), (((), (e1, ((), ((), (e2, ((), ((dxN a p Pb b O A n M fu Tl Sim κ mU mν mG Hr.hw fP fE Hr.hLw Hr.hcCE hlay c hfR hxf hxeI hMe hfue a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1), ((), (mc, ((), (tc hMB hfuB u2.1.2, (e3.1, ((), ((), (e3.2, ()))))))))))))))), ()))) : (pfD_accR a p O fP fB fE fC hdis hlay c hAR.1 (hAR.2 hd) hd (HLy (c + 1) hd)).V))
    (fun (_ : (OblivCircuit.Circuit.Tape (p.cA (c + 1)))) (u1 : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)]))) => GoodR (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG c xe (ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe a.L (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1) (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR (withR a p) c).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (((chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).prog (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1)).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A) :: (preA (withR a p) c).map liftH) x))))
    (fun (e2 : (OblivCircuit.Circuit.Tape (p.cA (c + 1)))) (u1 : segU (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)]))) (m : mU ((c + 1) / b.P0)) (mc : (OblivCircuit.Circuit.Tape (p.cB (c + 1)))) => ∀ rh' mh' t' ds' bh', (cstep a.NP a.hNP (fun k => b.L.getD k [])
        ((p1020 (withR a p) p O Hr.hw fP hlay fE Hr.hLw Hr.hcCE (c + 1) e2 (dxN a p Pb b O A n M fu Tl Sim κ mU mν mG Hr.hw fP fE Hr.hLw Hr.hcCE hlay c hfR hxf hxeI hMe hfue a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) mc).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR (withR a p) c).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (((chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).prog (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1)).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A) :: (preA (withR a p) c).map liftH) x)))).1.2 = (some (rh', mh', t'), ds', bh') →
        MrgM (withR a p) p Pb b A n M fu Tl Sim κ mU mν mG c m { (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1) with r := WOL.stC Pb c (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1).r } mh')
    (fun e2 u1 hP => hMrg xe (ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe a.L (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) _ (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR (withR a p) c).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (((chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).prog (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1)).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A) :: (preA (withR a p) c).map liftH) x))) e2 (dxN a p Pb b O A n M fu Tl Sim κ mU mν mG Hr.hw fP fE Hr.hLw Hr.hcCE hlay c hfR hxf hxeI hMe hfue a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) hP hxe (fun j hj hx =>
      (xtN_wR a p O Hr.hw fP hlay fE Hr.hLw Hr.hcCE (c + 1) a.L _ j hj hx).trans (Headline.WRelR9.hvX_dxN a p Pb b O A n M fu Tl Sim κ mU mν mG Hr.hw fP fE Hr.hLw Hr.hcCE hlay c hfR hxf hxeI hMe hfue xe
        (fun j _ hx => by rw [hxe]; exact hx) a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1 j hj hx hj)))
  refine ⟨κc, h1.trans (segν_split Pb A n M fu Tl Sim κ mU mν mG (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]) (WOL.WLab.gc c) ((c + 1) / b.P0) _ hacc).symm,
    h2.trans ?_, ?_⟩
  · exact ((accR_ν_binds a p O fP fB fE fC hdis hlay c H Hr hd HL).trans
      (nu_eq _ _ _ _ _ _ _ _ (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)]))) (segν (WPW Pb A n M fu Tl Sim κ mU mν mG) (Ev.bld ((c + 1) / b.P0) :: ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]))) (fun u1 => ((cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1), (dxN a p Pb b O A n M fu Tl Sim κ mU mν mG Hr.hw fP fE Hr.hLw Hr.hcCE hlay c hfR hxf hxeI hMe hfue a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1)))
        (law_pre a p Pb b O A n M fu Tl Sim κ mU mν mG fP fE fC hlay Hr.hw H.hLw H.hcC Hr.hcCE c hfR hM hfu hxf hxeI
          hMe hfue)
        (fun u2 => tc hMB hfuB u2.1.2) (law_bld a p Pb A n M fu Tl Sim κ mU mν mG fB c ((c + 1) / b.P0) ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]) hMB hfuB) _)).symm
  · intro q hq
    obtain ⟨u1, e1, e2, m, mc, u2, e3, rfl, hu1, hm, hu2, hQ⟩ := h3 q hq
    have hW := segg_split Pb O A n M fu Tl Sim κ mU mν mG (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]) c ((c + 1) / b.P0) _ hacc ω u1 m u2
    have hP := prog_split a p O fP fB fE fC hdis hlay c H Hr hd HL (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) e1 e2 (dxN a p Pb b O A n M fu Tl Sim κ mU mν mG Hr.hw fP fE Hr.hLw Hr.hcCE hlay c hfR hxf hxeI hMe hfue a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) mc (tc hMB hfuB u2.1.2) e3.1 e3.2
    have hS := cstep_six a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A)) (preA (withR a p) c) ((chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).prog (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1))
      (postBR (withR a p) c) (p1020 (withR a p) p O Hr.hw fP hlay fE Hr.hLw Hr.hcCE (c + 1) e2 (dxN a p Pb b O A n M fu Tl Sim κ mU mν mG Hr.hw fP fE Hr.hLw Hr.hcCE hlay c hfR hxf hxeI hMe hfue a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) mc)
      [PIns.up (pcU O (cBld (withR a p) p (c + 1)) (fB (p.tj (c + 1))) preB (postB (withR a p) p (c + 1)) (tc hMB hfuB u2.1.2))]
      (tailProg (withR a p) p (c + 1) e3.1) [PIns.up (endU c)] x
    dsimp only
    erw [hW]
    rw [hP]
    erw [hS]
    have hA : Bad (WPW Pb A n M fu Tl Sim κ mU mν mG) (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1) ∨ Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (rbd b.P0 WOL.glue b.T c ++ restA b.P0 b.KL WOL.glue b.T (c + 1)) (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1) ∨
        GoodR (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG c xe (ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe a.L (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1) (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR (withR a p) c).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (((chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).prog (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1)).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A) :: (preA (withR a p) c).map liftH) x))) := by
      rw [segg_pre a Pb b O A n M fu Tl Sim κ mU mν mG c ω u1]
      exact accPart (a := withR a p) (Pb := Pb) (b := b) (O := O) (A := A) (n := n) (M := M) (fu := fu) (Tl := Tl)
        (Sim := Sim) (κ := κ) (mU := mU) (mν := mν) (mG := mG) (hw := H.hw) (fP := fP) (fC := fC) (hLw := H.hLw)
        (hcC := H.hcC) (hlay := hlay) (c := c) (hfR := hfR) (hM := hM) (hfu := hfu) nbB HA hcT xe (ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe a.L (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) HLv hL8 hKL HC
        (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1 (Headline.WRelR4.extOK_ueOf (Pb := Pb) (b := b) (O := O) (A := A) (n := n) (M := M) (fu := fu) (Tl := Tl)
          (Sim := Sim) (κ := κ) (mU := mU) (mν := mν) (mG := mG) (c := c) xe hex a.L (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1 (ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe a.L (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) (fun _ _ _ => rfl))
        ω x hR
    have hrbd : rbd b.P0 WOL.glue b.T c = Ev.env (WOL.WLab.gc c) :: Ev.mrg ((c + 1) / b.P0) :: Ev.bld ((c + 1) / b.P0) :: ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]) := by
      simp only [rbd, hdW, if_true]; rfl
    have hfin : segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.bld ((c + 1) / b.P0)) (evg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.mrg ((c + 1) / b.P0))
        { (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1) with r := WOL.stC Pb c (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1).r } m) u2.1) u2.2 ∈
        (runF (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (rbd b.P0 WOL.glue b.T c) (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1)).support := by
      erw [hrbd]
      exact Headline.WRelR4.segg_supp (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ htokR (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1) ((), (m, u2)) (by
        erw [segν_env_mrg Pb A n M fu Tl Sim κ mU mν mG]
        exact (PMF.mem_support_bind_iff _ _ _).2 ⟨m, hm, (PMF.mem_support_map_iff _ _ _).2 ⟨u2, hu2, rfl⟩⟩)
    have hDO := fun (hD : Doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O (rbd b.P0 WOL.glue b.T c ++ restA b.P0 b.KL WOL.glue b.T (c + 1)) (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1)) =>
      (doom_append (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ _ _).1 hD _ hfin
    have htokE : ∀ e ∈ [Ev.env (WOL.WLab.gd c)], Ev.tok 0 e := fun e he => htokP e (List.mem_append_right _ he)
    rcases hA with hb | hD | hG
    · exact Or.inr (Or.inl (hDO (bad_doom (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ _ hb)))
    · exact Or.inr (Or.inl (hDO hD))
    · have hM2 := goodM_of (a := withR a p) (p := p) (R := R) (Pb := Pb) (b := b) (O := O) (A := A) (n := n) (M := M)
        (fu := fu) (Tl := Tl) (Sim := Sim) (κ := κ) (mU := mU) (mν := mν) (mG := mG) (hw := Hr.hw) (fP := fP)
        (hlay := hlay) (fE := fE) (hLw := Hr.hLw) (hcCE := Hr.hcCE) c xe (ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe a.L (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) m e2 (dxN a p Pb b O A n M fu Tl Sim κ mU mν mG Hr.hw fP fE Hr.hLw Hr.hcCE hlay c hfR hxf hxeI hMe hfue a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) mc (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1) (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR (withR a p) c).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (((chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).prog (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1)).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A) :: (preA (withR a p) c).map liftH) x))) hG HB.lay
        hxe hxf hbt hMe hfue
        (fun j hj hx => (xtN_wR a p O Hr.hw fP hlay fE Hr.hLw Hr.hcCE (c + 1) a.L _ j hj hx).trans
          (Headline.WRelR9.hvX_dxN a p Pb b O A n M fu Tl Sim κ mU mν mG Hr.hw fP fE Hr.hLw Hr.hcCE hlay c hfR hxf hxeI hMe hfue xe
            (fun j _ hx => by rw [hxe]; exact hx) a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1 j hj hx hj))
        (fun j hj hx => Headline.WRelR9.hgE_of (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG c xe (ueOf Pb b A n M fu Tl Sim κ mU mν mG c xe a.L (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1) (segg (WPW Pb A n M fu Tl Sim κ mU mν mG) 0 O (Ev.env (WOL.WLab.ga c) :: ((lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) ++ [Ev.env (WOL.WLab.gb c)])) ω u1) (cstep a.NP a.hNP (fun k => b.L.getD k []) ((postBR (withR a p) c).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (((chainD (withR a p) O H.hw fP fC H.hLw H.hcC c hlay a.L).prog (cvN (withR a p) Pb b O A n M fu Tl Sim κ mU mν mG H.hw fP fC H.hLw H.hcC hlay c hfR hM hfu a.L le_rfl (segSp (WPW Pb A n M fu Tl Sim κ mU mν mG) (lksN (Lab := WOL.WLab) b.P0 b.KL WOL.glue b.T c a.L) u1.2).1)).map liftH) (cstep a.NP a.hNP (fun k => b.L.getD k []) (PIns.up (reqU A) :: (preA (withR a p) c).map liftH) x))) hG
          (withR a p).cSp p.cCE hcostE j hj (hxf j hj hx) (by rw [hxe]; exact hx))
        hAx Hr.hnX hgk hnA htrA hsrc hfX hfS hImg (hD2 mc) (hQ hG)
      rcases Headline.WRelR7.bld_rel (withR a p) p R Pb b O A n M fu Tl Sim κ mU mν mG c fB HB hMB hfuB m _ _ hM2 u2.1
        with hb | hx | ho | hgp
      · exact Or.inl (bad_runF (WPW Pb A n M fu Tl Sim κ mU mν mG) O ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]) _ hb _
          (segg_supp_EE Pb O A n M fu Tl Sim κ mU mν mG ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]) htokP (post_ev b c) _ u2.2))
      · obtain ⟨Cb, Cl, Ce, Sp, hc, hSp, hCb⟩ := hcB
        exact Or.inr (Or.inl ((doom_append (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ _ _).1
          (Headline.WRelR9.doom_bld (WPW Pb A n M fu Tl Sim κ mU mν mG) O WOL.glue b.P0 b.KL b.T hP0 hKpos hcT hdW hc ((withR a p).cSp (p.tj (c + 1)))
            (p.cCB (p.tj (c + 1))) hSp hCb _ (Or.inl hx)) _
          (segg_supp_EE Pb O A n M fu Tl Sim κ mU mν mG ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]) htokP (post_ev b c) _ u2.2)))
      · obtain ⟨Cb, Cl, Ce, Sp, hc, hSp, hCb⟩ := hcB
        exact Or.inr (Or.inl ((doom_append (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ _ _).1
          (Headline.WRelR9.doom_bld (WPW Pb A n M fu Tl Sim κ mU mν mG) O WOL.glue b.P0 b.KL b.T hP0 hKpos hcT hdW hc ((withR a p).cSp (p.tj (c + 1)))
            (p.cCB (p.tj (c + 1))) hSp hCb _ (Or.inr ho)) _
          (segg_supp_EE Pb O A n M fu Tl Sim κ mU mν mG ((if c + 1 = b.T then [Ev.ext ((c + 1) / b.P0)] else []) ++ [Ev.env (WOL.WLab.gd c)]) htokP (post_ev b c) _ u2.2)))
      · have hq := Headline.WRelR8.goodQ_of_P (withR a p) p R Pb b O A n M fu Tl Sim κ mU mν mG c _ _ hgp
        rcases post_rel a p R Pb b O A n M fu Tl Sim κ mU mν mG c HB.hne e3.1 (HD e3.1) htokE _ rfl _ _ hq u2.2
          with hb | hg
        · exact Or.inl hb
        · exact Or.inr (Or.inr hg)
end main
end Headline.WRelR12
end
section
set_option autoImplicit false
namespace Headline.RebM
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5 Headline.WRelR6 Headline.WRelR7 Headline.WRelR8 Headline.WRelR4 Headline.WAccF Headline.WRelR12 Headline.PData
variable {w : ℕ}
section main
open Classical
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon (withR a p) p m₁ m₂) (Pb : WOL.Pub w) (b : BP)
  (O : Oracle w) {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (fP : ℕ) (fB fE fC : ℕ → ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem stepRel_rebW_M (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
    (HLy : ∀ c, a.due c = true → RLay a p c) (c : ℕ) (hAR : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)))
    (hd : a.due (c + 1) = true) (hcT : c < b.T) (hKL : b.KL = a.L) (hP0 : 0 < b.P0) (hKpos : 0 < b.KL)
    (hdW : due b.P0 (c + 1) = true)
    (nbB : ℕ) (HA : HypA (withR a p) Pb b (NL := NL) c nbB) (HC : HypCR (withR a p) Pb b c)
    (hL8 : 8 * a.L ≤ 2 ^ w)
    (xe : ℕ → Bool) (hxe : ∀ j, xe j = p.xl (c + 1) j)
    (HLv : ∀ j < a.L, LevR (m₁ := m₁) (m₂ := m₂) (withR a p) Pb b n M fu c j xe)
    (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
    (hM : ∀ j < a.L, a.full c j = true → M (bt b.KL (c / b.P0) j) = a.Mc c j)
    (hfu : ∀ j < a.L, a.full c j = true → fu (bt b.KL (c / b.P0) j) = fC j)
    (hxf : ∀ j < (withR a p).L, p.xl (c + 1) j = true → (withR a p).full c j = true)
    (hMe : ∀ j < (withR a p).L, p.xl (c + 1) j = true →
      M (bt b.KL (c / b.P0) j) = (cExt (withR a p) p (c + 1) j).M)
    (hfue : ∀ j < (withR a p).L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j)
    (hbt : ∀ j j', j < (withR a p).L → j' < (withR a p).L → (withR a p).full c j = true →
      (withR a p).full c j' = true → bt b.KL (c / b.P0) j = bt b.KL (c / b.P0) j' → j = j')
    (hcostE : ∀ j < (withR a p).L, (withR a p).full c j = true → xe j = true →
      ∃ (Cb Cl Ce : ℝ) (Sp : ℕ), OblivHT2.HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j))
        (fu (bt b.KL (c / b.P0) j)) Cb Cl Ce Sp ∧ Ce ≤ (p.cCE j : ℝ) ∧ Sp ≤ (withR a p).cSp j)
    (hAx : ∀ l < p.nX, p.xa0 + 0 + l < (withR a p).NP)
    (hgk : gokT (withR a p).SpP (p.CX (c + 1)) (sumLen b.L (b.ipF c + Dict.cnt ((withR a p).pL c) +
        Dict.cnt ((withR a p).pI c)))
      ((List.range p.nX).map fun l => b.L.getD (b.ipF c + Dict.cnt ((withR a p).pL c) +
        Dict.cnt ((withR a p).pI c) + l) []) = true)
    (hnA : Pb.nA c = p.nX) (htrA : Pb.trA c = WRelQ.trAg (withR a p) p c)
    (hsrc : Pb.srcs c = (WRelQ.xlv (withR a p) p (c + 1)).map fun j => bt b.KL (c / b.P0) j)
    (hfX : ∀ j < (withR a p).L, p.xl (c + 1) j = true → ∀ y, (withR a p).csb j ≤ y →
      y < (withR a p).cbase j + (withR a p).cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < (withR a p).sbP ∨ (withR a p).sbP + 990 ≤ y) ∧
      ∀ (t : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (m : Mem w), OblivCircuit.Circuit.run (p.cA (c + 1)) t m y = m y)
    (hfS : ∀ j < (withR a p).L, (withR a p).full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) →
      ∀ y, (withR a p).csb j ≤ y → y < (withR a p).cbase j + (withR a p).cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < (withR a p).sbP ∨ (withR a p).sbP + 990 ≤ y) ∧
      (∀ (t : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (m : Mem w),
        OblivCircuit.Circuit.run (p.cA (c + 1)) t m y = m y) ∧
      (∀ (t : OblivCircuit.Circuit.Tape (p.cB (c + 1))) (m : Mem w),
        OblivCircuit.Circuit.run (p.cB (c + 1)) t m y = m y))
    (hImg : ∀ (mL : Mem w) (V : List (Ent w)) (rr : Regs w 1021) (m : Mem w),
      Rep mL b.lv (b.cDf c + 1) b.bB (b.nEf c) (V ++ arr mL b.bB (b.nEf c)) → (∀ e ∈ V, tagSt (e 1) = 0) →
      arr (svMem (withR a p).sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990) (p.xout + R.xB) (R.nEo (c + 1)) =
          arr mL b.bB (b.nEf c) ∧
        ∀ k, (vImg (withR a p) p R (c + 1) (svMem (withR a p).sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990)).find? (fk k) =
          (V ++ arr mL b.bB (b.nEf c)).find? (fk k))
    (hD2 : ∀ (vB : OblivCircuit.Circuit.Tape (p.cB (c + 1))) (m : Mem w) (mem3 : ℕ → Mem w),
      arr (OblivCircuit.Circuit.run (p.cB (c + 1)) vB (mrgN (withR a p) p (c + 1) m mem3 (withR a p).L)) R.d2 (R.n2 (c + 1)) =
        arr m R.d2 (R.n2 (c + 1)))
    (HB : HypB (withR a p) p R Pb b c)
    (hMB : M ((c + 1) / b.P0) = (cBld (withR a p) p (c + 1)).M) (hfuB : fu ((c + 1) / b.P0) = fB (p.tj (c + 1)))
    (hcB : ∃ (Cb Cl Ce : ℝ) (Sp : ℕ), OblivHT2.HTCostX (n ((c + 1) / b.P0)) m₁ m₂ (M ((c + 1) / b.P0))
      (fu ((c + 1) / b.P0)) Cb Cl Ce Sp ∧ Sp ≤ (withR a p).cSp (p.tj (c + 1)) ∧ Cb ≤ (p.cCB (p.tj (c + 1)) : ℝ))
    (HD : ∀ v, HypD (withR a p) p R Pb b n c v)
    (hMrg : MrgHyp (withR a p) p Pb b O A n M fu Tl Sim κ mU mν mG (hAR.2 hd).hw fP hlay fE (hAR.2 hd).hLw
      (hAR.2 hd).hcCE c hMe hfue) :
    StepRel (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (νAccM a p O fB fE fC)
      (progAccM a p O fB fE fC) A (fun k => b.L.getD k []) (acc b.P0 b.KL WOL.glue b.T)
      (RelA (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue) c :=
  accM_transfer a p O fP fB fE fC hdis hlay HLy
    (fun V ν prog => StepRel (V := V) (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP ν prog A
      (fun k => b.L.getD k []) (acc b.P0 b.KL WOL.glue b.T)
      (RelA (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue) c)
    (stepRel_rebW a p R Pb b O A n M fu Tl Sim κ mU mν mG fP fB fE fC hdis hlay HLy c hAR hd hcT hKL hP0 hKpos hdW
      nbB HA HC hL8 xe hxe HLv hfR hM hfu hxf hMe hfue hbt hcostE hAx hgk hnA htrA hsrc hfX hfS hImg hD2 HB hMB
      hfuB hcB HD hMrg)
end main
end Headline.RebM
end

-- ===== solution =====
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict
  Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
  Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun
  Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild
  Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark
  Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5 Headline.WRelR6
  Headline.WRelR7 Headline.WRelR8 Headline.WRelR4 Headline.WAccF Headline.WRelR12 Headline.PData
open Classical
open Headline Headline.RebM

variable {w : ℕ}
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon (withR a p) p m₁ m₂) (Pb : WOL.Pub w) (b : BP)
  (O : Oracle w) {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (fP : ℕ) (fB fE fC : ℕ → ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))

theorem solution (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
    (HLy : ∀ c, a.due c = true → RLay a p c) (c : ℕ) (hAR : AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)))
    (hd : a.due (c + 1) = true) (hcT : c < b.T) (hKL : b.KL = a.L) (hP0 : 0 < b.P0) (hKpos : 0 < b.KL)
    (hdW : due b.P0 (c + 1) = true)
    (nbB : ℕ) (HA : HypA (withR a p) Pb b (NL := NL) c nbB) (HC : HypCR (withR a p) Pb b c)
    (hL8 : 8 * a.L ≤ 2 ^ w)
    (xe : ℕ → Bool) (hxe : ∀ j, xe j = p.xl (c + 1) j)
    (HLv : ∀ j < a.L, LevR (m₁ := m₁) (m₂ := m₂) (withR a p) Pb b n M fu c j xe)
    (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
    (hM : ∀ j < a.L, a.full c j = true → M (bt b.KL (c / b.P0) j) = a.Mc c j)
    (hfu : ∀ j < a.L, a.full c j = true → fu (bt b.KL (c / b.P0) j) = fC j)
    (hxf : ∀ j < (withR a p).L, p.xl (c + 1) j = true → (withR a p).full c j = true)
    (hMe : ∀ j < (withR a p).L, p.xl (c + 1) j = true →
      M (bt b.KL (c / b.P0) j) = (cExt (withR a p) p (c + 1) j).M)
    (hfue : ∀ j < (withR a p).L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j)
    (hbt : ∀ j j', j < (withR a p).L → j' < (withR a p).L → (withR a p).full c j = true →
      (withR a p).full c j' = true → bt b.KL (c / b.P0) j = bt b.KL (c / b.P0) j' → j = j')
    (hcostE : ∀ j < (withR a p).L, (withR a p).full c j = true → xe j = true →
      ∃ (Cb Cl Ce : ℝ) (Sp : ℕ), OblivHT2.HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j))
        (fu (bt b.KL (c / b.P0) j)) Cb Cl Ce Sp ∧ Ce ≤ (p.cCE j : ℝ) ∧ Sp ≤ (withR a p).cSp j)
    (hAx : ∀ l < p.nX, p.xa0 + 0 + l < (withR a p).NP)
    (hgk : gokT (withR a p).SpP (p.CX (c + 1)) (sumLen b.L (b.ipF c + Dict.cnt ((withR a p).pL c) +
        Dict.cnt ((withR a p).pI c)))
      ((List.range p.nX).map fun l => b.L.getD (b.ipF c + Dict.cnt ((withR a p).pL c) +
        Dict.cnt ((withR a p).pI c) + l) []) = true)
    (hnA : Pb.nA c = p.nX) (htrA : Pb.trA c = WRelQ.trAg (withR a p) p c)
    (hsrc : Pb.srcs c = (WRelQ.xlv (withR a p) p (c + 1)).map fun j => bt b.KL (c / b.P0) j)
    (hfX : ∀ j < (withR a p).L, p.xl (c + 1) j = true → ∀ y, (withR a p).csb j ≤ y →
      y < (withR a p).cbase j + (withR a p).cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < (withR a p).sbP ∨ (withR a p).sbP + 990 ≤ y) ∧
      ∀ (t : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (m : Mem w), OblivCircuit.Circuit.run (p.cA (c + 1)) t m y = m y)
    (hfS : ∀ j < (withR a p).L, (withR a p).full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) →
      ∀ y, (withR a p).csb j ≤ y → y < (withR a p).cbase j + (withR a p).cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < (withR a p).sbP ∨ (withR a p).sbP + 990 ≤ y) ∧
      (∀ (t : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (m : Mem w),
        OblivCircuit.Circuit.run (p.cA (c + 1)) t m y = m y) ∧
      (∀ (t : OblivCircuit.Circuit.Tape (p.cB (c + 1))) (m : Mem w),
        OblivCircuit.Circuit.run (p.cB (c + 1)) t m y = m y))
    (hImg : ∀ (mL : Mem w) (V : List (Ent w)) (rr : Regs w 1021) (m : Mem w),
      Rep mL b.lv (b.cDf c + 1) b.bB (b.nEf c) (V ++ arr mL b.bB (b.nEf c)) → (∀ e ∈ V, tagSt (e 1) = 0) →
      arr (svMem (withR a p).sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990) (p.xout + R.xB) (R.nEo (c + 1)) =
          arr mL b.bB (b.nEf c) ∧
        ∀ k, (vImg (withR a p) p R (c + 1) (svMem (withR a p).sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990)).find? (fk k) =
          (V ++ arr mL b.bB (b.nEf c)).find? (fk k))
    (hD2 : ∀ (vB : OblivCircuit.Circuit.Tape (p.cB (c + 1))) (m : Mem w) (mem3 : ℕ → Mem w),
      arr (OblivCircuit.Circuit.run (p.cB (c + 1)) vB (mrgN (withR a p) p (c + 1) m mem3 (withR a p).L)) R.d2 (R.n2 (c + 1)) =
        arr m R.d2 (R.n2 (c + 1)))
    (HB : HypB (withR a p) p R Pb b c)
    (hMB : M ((c + 1) / b.P0) = (cBld (withR a p) p (c + 1)).M) (hfuB : fu ((c + 1) / b.P0) = fB (p.tj (c + 1)))
    (hcB : ∃ (Cb Cl Ce : ℝ) (Sp : ℕ), OblivHT2.HTCostX (n ((c + 1) / b.P0)) m₁ m₂ (M ((c + 1) / b.P0))
      (fu ((c + 1) / b.P0)) Cb Cl Ce Sp ∧ Sp ≤ (withR a p).cSp (p.tj (c + 1)) ∧ Cb ≤ (p.cCB (p.tj (c + 1)) : ℝ))
    (HD : ∀ v, HypD (withR a p) p R Pb b n c v)
    (hMrg : MrgHyp (withR a p) p Pb b O A n M fu Tl Sim κ mU mν mG (hAR.2 hd).hw fP hlay fE (hAR.2 hd).hLw
      (hAR.2 hd).hcCE c hMe hfue) :
    StepRel (WPW Pb A n M fu Tl Sim κ mU mν mG) O a.NP a.hNP (νAccM a p O fB fE fC)
      (progAccM a p O fB fE fC) A (fun k => b.L.getD k []) (acc b.P0 b.KL WOL.glue b.T)
      (RelA (withR a p) Pb b (WPW Pb A n M fu Tl Sim κ mU mν mG) (fun r => r) O WOL.glue) c :=
  @Headline.RebM.stepRel_rebW_M w m₁ m₂ a p R Pb b O NL A n M fu Tl Sim κ mU mν mG fP fB fE fC hlay hdis HLy c hAR hd hcT hKL hP0 hKpos hdW nbB HA HC hL8 xe hxe HLv hfR hM hfu hxf hMe hfue hbt hcostE hAx hgk hnA htrA hsrc hfX hfS hImg hD2 HB hMB hfuB hcB HD hMrg
