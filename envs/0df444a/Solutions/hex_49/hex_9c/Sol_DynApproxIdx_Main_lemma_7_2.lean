-- Prove2me | solution 1 for DynApproxIdx.Main.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:27:34.784762+00:00
-- url     : https://prove2.me/submissions/d04e3e40-b288-44d6-9c5e-68f186afbf47

import Mathlib
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings
import Definitions.hex_19.hex_70.Def_HammingSumset729_Approximation_Strings
import Definitions.hex_04.hex_74.Def_DynApproxIdx_Main_Strings

open DynApproxIdx.Main PMEdits.Main

private abbrev CutSegment := ℕ × ℕ
private abbrev ordered (x y : CutSegment) := x.2 ≤ y.1
private abbrev inside (p : ℕ) (x : CutSegment) := x.1 ≤ p ∧ p < x.2
private abbrev proper (l : List CutSegment) := ∀ x ∈ l, x.1 < x.2
private abbrev bank (I l : List CutSegment) := (l.filter fun x => x ∈ I).length
private abbrev mass (l : List CutSegment) := (l.map ilen).sum

private theorem chain_info (a : CutSegment) (l : List CutSegment) (m : ℕ)
    (hp : proper (a::l)) (hc : (a::l).IsChain (fun x y => x.2 = y.1))
    (hl : ∀ x ∈ (a::l).getLast?, x.2 = m) :
    (a::l).Pairwise ordered ∧ mass (a::l) = m-a.1 ∧ a.1 ≤ m ∧ ∀ x ∈ a::l, a.1 ≤ x.1 := by
  induction l generalizing a with
  | nil =>
    have H := hl a (by simp)
    have hlt := hp a (by simp)
    simp [mass,ilen,H] at *
    omega
  | cons b l ih =>
    have he := (List.isChain_cons_cons.mp hc).1
    have H := ih b (fun x hx => hp x (by simp [hx])) (List.isChain_cons_cons.mp hc).2
      (by simpa using hl)
    obtain ⟨hb,hm,ht,hpos⟩ := H
    have ha := hp a (by simp)
    have hf : ∀ x ∈ b::l, a.2 ≤ x.1 := by intro x hx; exact he ▸ hpos x hx
    refine ⟨List.pairwise_cons.mpr ⟨hf,hb⟩,?_,by omega,?_⟩
    · change ilen a + mass (b::l) = _
      rw [hm]; dsimp [ilen]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact ha.le.trans (hf x hx)

private def piece (a b : ℕ) : List CutSegment := if a < b then [(a,b)] else []
private def splitPiece (x : CutSegment) (p : ℕ) := piece x.1 p ++ piece (p+1) x.2

private theorem split_info (x : CutSegment) (p : ℕ) (hi : inside p x) :
    proper (splitPiece x p) ∧ (splitPiece x p).Pairwise ordered ∧
    (∀ y ∈ splitPiece x p, Subinterval y x ∧ ¬inside p y) ∧
    (splitPiece x p).length ≤ 2 ∧ ilen x ≤ mass (splitPiece x p)+1 := by
  obtain ⟨a,b⟩ := x
  change a ≤ p ∧ p < b at hi
  by_cases ha : a < p <;> by_cases hb : p+1 < b <;>
    simp [splitPiece,piece,ha,hb,proper,Subinterval,inside,ordered,ilen,mass] <;> omega

private theorem within_self (x : CutSegment) : Subinterval x x := ⟨le_rfl,le_rfl⟩
private theorem within_trans {x y z : CutSegment} (h : Subinterval x y) (h' : Subinterval y z) :
    Subinterval x z := ⟨h'.1.trans h.1,h.2.trans h'.2⟩

private theorem puncture (orig : List CutSegment) (p : ℕ) (J : List CutSegment)
    (hp : proper J) (hs : J.Pairwise ordered) :
    ∃ V : List CutSegment, proper V ∧ V.Pairwise ordered ∧
      (∀ x ∈ V, (∃ y ∈ J, Subinterval x y) ∧ ¬inside p x) ∧
      V.length ≤ J.length+1 ∧ mass J ≤ mass V+1 ∧ bank orig J ≤ bank orig V+1 := by
  induction J with
  | nil => exact ⟨[],by simp [proper],by simp,by simp,by simp,by simp [mass],by simp [bank]⟩
  | cons a l ih =>
    obtain ⟨hfront,hord⟩ := List.pairwise_cons.mp hs
    have hrest : proper l := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    by_cases hit : inside p a
    · let F := splitPiece a p
      obtain ⟨hF,hFo,hinfo,hn,hm⟩ := split_info a p hit
      refine ⟨F++l,?_,?_,?_,?_,?_,?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h|h
        · exact hF x h
        · exact hrest x h
      · apply List.pairwise_append.mpr
        exact ⟨hFo,hord,fun x hx y hy => ((hinfo x hx).1.2).trans (hfront y hy)⟩
      · intro x hx
        rcases List.mem_append.mp hx with H|H
        · exact ⟨⟨a,by simp,(hinfo x H).1⟩,(hinfo x H).2⟩
        · refine ⟨⟨x,by simp [H],within_self x⟩,?_⟩
          have hd := hfront x H
          exact fun h => (hit.2.trans_le (hd.trans h.1)).false
      · dsimp [F]; simp only [List.length_append]; omega
      · change ilen a + mass l ≤ mass (F++l)+1
        have HF : mass (F++l) = mass F + mass l := by simp [mass]
        rw [HF]; dsimp [F]; omega
      · by_cases HA : a ∈ orig <;> simp [bank,HA]
        all_goals omega
    · obtain ⟨V,hV,hVo,hinfo,hn,hm,hbank⟩ := ih hrest hord
      refine ⟨a::V,?_,?_,?_,?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hp x (by simp)
        · exact hV x hx
      · apply List.pairwise_cons.mpr
        refine ⟨?_,hVo⟩
        intro x hx
        obtain ⟨y,hy,hxy⟩ := (hinfo x hx).1
        exact (hfront y hy).trans hxy.1
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨⟨x,by simp,within_self x⟩,hit⟩
        · obtain ⟨y,hy,hxy⟩ := (hinfo x hx).1
          exact ⟨⟨y,by simp [hy],hxy⟩,(hinfo x hx).2⟩
      · simp only [List.length_cons]; omega
      · change ilen a + mass l ≤ ilen a + mass V + 1
        omega
      · by_cases HA : a ∈ orig <;> simp [bank,HA] at hbank ⊢ <;> omega

private theorem remove_all (orig J : List CutSegment) (D : List ℕ)
    (hp : proper J) (ho : J.Pairwise ordered) :
    ∃ V : List CutSegment, proper V ∧ V.Pairwise ordered ∧
      (∀ x ∈ V, (∃ y ∈ J, Subinterval x y) ∧ ∀ p ∈ D, ¬inside p x) ∧
      V.length ≤ J.length+D.length ∧ mass J ≤ mass V+D.length ∧
        bank orig J ≤ bank orig V+D.length := by
  induction D generalizing J with
  | nil =>
    exact ⟨J,hp,ho,fun x hx => ⟨⟨x,hx,within_self x⟩,by simp⟩,by simp,by simp,by simp⟩
  | cons p ds ih =>
    obtain ⟨A,hA,hAo,hinfo,hn,hm,hbank⟩ := puncture orig p J hp ho
    obtain ⟨V,hV,hVo,hinfo',hn',hm',hbank'⟩ := ih A hA hAo
    refine ⟨V,hV,hVo,?_,by simp; omega,by simp; omega,by simp; omega⟩
    intro x hx
    obtain ⟨a,ha,hxa⟩ := (hinfo' x hx).1
    obtain ⟨b,hb,hab⟩ := (hinfo a ha).1
    refine ⟨⟨b,hb,within_trans hxa hab⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact fun H => (hinfo a ha).2 ⟨hxa.1.trans H.1,H.2.trans_le hxa.2⟩
    · exact (hinfo' x hx).2 q hq

private def bad (start : ℕ) : List ℕ → List ℕ → List ℕ
  | x::xs,y::ys => (if x=y then [] else [start]) ++ bad (start+1) xs ys
  | _,_ => []

private theorem bad_len (a : ℕ) (P X : List ℕ) :
    (bad a P X).length = HammingSumset729.Approximation.distance P X := by
  induction P generalizing X a with
  | nil => cases X <;> simp [bad,HammingSumset729.Approximation.distance]
  | cons p P ih =>
    cases X with
    | nil => simp [bad,HammingSumset729.Approximation.distance]
    | cons x X =>
      by_cases h : p=x <;>
        simp [bad,h,HammingSumset729.Approximation.distance,ih,Nat.add_comm]

private theorem find_bad (a i : ℕ) (P X : List ℕ) (hPX : X.length=P.length) (hi : i<P.length)
    (hne : P[i]? ≠ X[i]?) : a+i ∈ bad a P X := by
  induction P generalizing X a i with
  | nil => simp at hi
  | cons p P ih =>
    cases X with
    | nil => simp at hPX
    | cons x X =>
      cases i with
      | zero =>
        have h : p≠x := by simpa using hne
        simp [bad,h]
      | succ i =>
        have H := ih (a+1) i X (by simpa using hPX) (by simpa using hi) (by simpa using hne)
        rw [bad, List.mem_append]
        right
        simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H

private theorem frag_eq (P X : List ℕ) (hPX : X.length=P.length) (x : CutSegment)
    (h : ∀ p ∈ bad 0 P X, ¬inside p x) : frag X x.1 x.2 = frag P x.1 x.2 := by
  apply List.ext_getElem
  · simp [frag,hPX]
  · intro i hX hP
    have hleft := hP
    simp [frag] at hleft
    have hidx : x.1+i < P.length := by omega
    have hidx' : x.1+i < X.length := by omega
    have hg : P[x.1+i]? = X[x.1+i]? := by
      by_contra ne
      have hb := find_bad 0 (x.1+i) P X hPX hidx ne
      exact h (x.1+i) (by simpa using hb) ⟨by omega,by omega⟩
    have he : X[x.1+i] = P[x.1+i] := by simpa [hidx,hidx'] using hg.symm
    simpa only [frag,List.getElem_take,List.getElem_drop] using he

theorem solution (P X : List ℕ) (hPX : X.length = P.length) (I : List (ℕ × ℕ)) (k : ℕ)
    (hI : IsSortedPartition P.length I)
    (hk : k = HammingSumset729.Approximation.distance P X) (hkt : k < I.length) :
    ∃ J : List (ℕ × ℕ), IsSortedDisjoint J ∧
      (J.length ≤ I.length + k ∧ P.length ≤ (J.map ilen).sum + k ∧
        ∀ x ∈ J, ∃ y ∈ I, Subinterval x y) ∧
      (∀ x ∈ J, frag X x.1 x.2 = frag P x.1 x.2) ∧
      (I.length ≤ J.length + k ∧ I.length ≤ (J.filter fun x => x ∈ I).length + k) := by
  obtain ⟨hp,hchain,hfirst,hlast,hempty⟩ := hI
  have H : I.Pairwise ordered ∧ mass I = P.length := by
    cases I with
    | nil => exact ⟨by simp,by simp [mass,hempty rfl]⟩
    | cons a l =>
      obtain ⟨hpair,hm,_,_⟩ := chain_info a l P.length hp hchain hlast
      exact ⟨hpair,by simpa [hfirst a (by simp)] using hm⟩
  obtain ⟨J,hJ,hJo,hinfo,hn,hm,hb⟩ := remove_all I I (bad 0 P X) hp H.1
  have hd : (bad 0 P X).length = k := (bad_len 0 P X).trans hk.symm
  have original : bank I I = I.length := by
    unfold bank; rw [List.filter_eq_self.mpr]; simp
  rw [original,hd] at hb
  rw [H.2,hd] at hm
  rw [hd] at hn
  refine ⟨J,⟨hJ,hJo.isChain⟩,⟨hn,hm,fun x hx => (hinfo x hx).1⟩,
    fun x hx => frag_eq P X hPX x (hinfo x hx).2,?_,hb⟩
  exact hb.trans (Nat.add_le_add_right (List.length_filter_le ..) k)
