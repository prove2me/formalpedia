-- Prove2me | solution 1 for ExactPatternStream.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:06:33.696942+00:00
-- url     : https://prove2.me/submissions/20209145-7ea1-4b08-ae18-281e479ccf3d

import Mathlib
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Theorems.hex_0d.hex_4d.Thm_ExactPatternStream_lemma_4_7
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Theorems.hex_9a.hex_d4.Thm_ExactPatternStream_lemma_7_5
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Mathlib.NumberTheory.Bertrand
import Theorems.hex_20.hex_2c.Thm_ExactPatternStream_lemma_7_3

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

theorem shift_mono (c p : ℕ) (zs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    padShift c i p zs  ≤  padShift c j p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons a zs ih =>
    simp only [padShift]
    split_ifs <;> first | omega | exact Nat.add_le_add_left (ih _) _

theorem rho_strict {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u : α) (c : ℕ) (v : α) : StrictMono (padRho S A u c v) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (shift_mono c 0 _ hij.le)

theorem expand_eq {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (hm : StrictMono ρ)
    {j : ℕ} (hj : j<S.length) :
    (expand S ρ z).getD (ρ j) z=S.getD j z := by
  have he : (List.range S.length).find? (fun i => ρ i == ρ j)=some j := by
    cases h : (List.range S.length).find? (fun i => ρ i == ρ j) with
    | none =>
      have hbad := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
      simp at hbad
    | some k =>
      have htest := List.find?_some h
      change (ρ k == ρ j)=true at htest
      exact congrArg some (hm.injective (beq_iff_eq.mp htest))
  have hbound := hm hj
  simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hbound,he]

theorem expand_other {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (j : ℕ)
    (hn : ∀ i<S.length, ρ i≠j) : (expand S ρ z).getD j z=z := by
  have he : (List.range S.length).find? (fun i => ρ i == j)=none := by
    apply List.find?_eq_none.mpr
    intro k hk
    simp [hn k (List.mem_range.mp hk)]
  by_cases hj : j<ρ S.length <;>
    simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,he]

/-- Equal intervals of payloads, with identical relative images of every boundary,
expand to equal payload intervals. This also covers the padding lying between two payloads. -/
theorem expand_aligned {α : Type*} (S T : List α) (r t : ℕ → ℕ) (z : α)
    (hr : StrictMono r) (ht : StrictMono t) (a b n : ℕ) (ha : a+n ≤ S.length) (hb : b+n ≤ T.length)
    (hs : slice S a (a+n)=slice T b (b+n))
    (hpos : ∀ j ≤ n, r (a+j)-r a=t (b+j)-t b) :
    slice (expand S r z) (r a) (r (a+n)) = slice (expand T t z) (t b) (t (b+n)) := by
  have slen (A : List α) {i j : ℕ} (h : j ≤ A.length) :
      (slice A i j).length=j-i := by simp [slice]; omega
  have hA : r (a+n) ≤ (expand S r z).length := by simpa [expand] using hr.monotone ha
  have hB : t (b+n) ≤ (expand T t z).length := by simpa [expand] using ht.monotone hb
  apply List.ext_getElem (by rw [slen _ hA,slen _ hB,hpos n le_rfl])
  intro i hi hj
  rw [slen _ hA] at hi
  rw [slen _ hB] at hj
  have hx : r a+i<r (a+n) := by omega
  have hy : t b+i<t (b+n) := by omega
  have raw (j : ℕ) (h : j<n) : S.getD (a+j) z=T.getD (b+j) z := by
    have hm : j<(slice S a (a+n)).length := by rw [slen _ ha]; omega
    have he := List.getElem_of_eq hs hm
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show a+j<S.length by omega),
      List.getElem?_eq_getElem (show b+j<T.length by omega)] using he
  have heq : (expand S r z).getD (r a+i) z = (expand T t z).getD (t b+i) z := by
    by_cases he : ∃ j<n, r (a+j)=r a+i
    · obtain ⟨j,hj',h1⟩ := he
      have h₂ := hpos j hj'.le
      have hm : t b ≤ t (b+j) := ht.monotone (by omega)
      have h2 : t (b+j)=t b+i := by omega
      rw [← h1,← h2,expand_eq _ _ _ hr (by omega),expand_eq _ _ _ ht (by omega)]
      exact raw _ hj'
    · rw [expand_other,expand_other]
      · intro k _ hk
        have hka : b ≤ k := ht.le_iff_le.mp (by omega)
        have hkb : k<b+n := ht.lt_iff_lt.mp (by omega)
        apply he
        refine ⟨k-b,by omega,?_⟩
        have h := hpos (k-b) (by omega)
        rw [show b+(k-b)=k by omega] at h
        have := hr.monotone (show a ≤ a+(k-b) by omega)
        omega
      · intro k _ hk
        have hka : a ≤ k := hr.le_iff_le.mp (by omega)
        have hkb : k<a+n := hr.lt_iff_lt.mp (by omega)
        exact he ⟨k-a,by omega,by rwa [show a+(k-a)=k by omega]⟩
  simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hx.trans_le hA),
    List.getElem?_eq_getElem (hy.trans_le hB)] using heq

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

theorem position_split {α : Type*} (S : List α) (r : ℕ → ℕ) (h : StrictMono r)
    (pad : α) (q : ℕ) (hq : q<S.length) :
    let H:=expand S r pad
    slice H (r q) (r (q+1)) =
      S[q] :: List.replicate (r (q+1)-r q-1) pad := by
  let H := expand S r pad
  have hspan : r q<r (q+1) := h (Nat.lt_succ_self q)
  have hmax : r (q+1) ≤ H.length := by simpa [H,expand] using h.monotone hq
  have hlen : (slice H (r q) (r (q+1))).length = r (q+1)-r q := by simp [slice]; omega
  change slice H (r q) (r (q+1)) = _
  have hlenR : (slice H (r q) (r (q+1))).length=(S[q] :: List.replicate (r (q+1)-r q-1) pad).length := by
    rw [hlen]; simp only [List.length_cons,List.length_replicate]; omega
  apply List.ext_getElem hlenR
  intro i hi _
  rw [hlen] at hi
  have hxi : r q+i<H.length := by omega
  cases i with
  | zero =>
    have he := expand_eq S r pad h hq
    simpa [H,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show r q<H.length by omega),
      List.getElem?_eq_getElem hq] using he
  | succ i =>
    have he := expand_other S r pad (r q+(i+1)) (by
      intro k _ hk
      have hl : q<k := h.lt_iff_lt.mp (by omega)
      have hu : k<q+1 := h.lt_iff_lt.mp (by omega)
      omega)
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hxi,H] using he

theorem erase_pad_leaves (i w n : ℕ) :
    erase (leavesOf (List.replicate n (ParseTree.padding i w))) .hash=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [List.replicate_succ,leavesOf,ParseTree.leaves,erase,List.filter_append] using ih

/-- Padding before an original node cannot change any raw letter before it. -/
theorem erased_prefix (S : List ParseTree) (r : ℕ→ℕ) (h : StrictMono r) (hz : r 0=0)
    (i w q : ℕ) (hq : q ≤ S.length) :
    erase (leavesOf ((expand S r (.padding i w)).take (r q))) .hash =
      erase (leavesOf (S.take q)) .hash := by
  induction q with
  | zero => simp [hz]
  | succ q ih =>
    specialize ih (by omega)
    let H := expand S r (.padding i w)
    have hs := position_split S r h (.padding i w) q hq
    rw [prefix_split H (r q) (r (q+1)) (h.monotone (by omega)),hs,
      List.take_succ_eq_append_getElem (by omega : q<S.length)]
    simp only [leaves_append,List.singleton_append]
    change erase (leavesOf (H.take (r q)) ++ (S[q].leaves ++
      leavesOf (List.replicate (r (q+1)-r q-1) (.padding i w)))) .hash = _
    simp only [erase,List.filter_append] at ih ⊢
    rw [ih]
    have hp := erase_pad_leaves i w (r (q+1)-r q-1)
    simp only [erase] at hp
    simp [hp,leavesOf,ParseTree.leaves]

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

theorem flat_length {A B : Type*} (f : A → List B) (xs : List A) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.add_comm]

theorem flat_take_drop {A B : Type*} (f : A → List B) (xs : List A) (q k : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) :
    (xs.flatMap f).take (k*q) = (xs.take k).flatMap f ∧
    (xs.flatMap f).drop (k*q) = (xs.drop k).flatMap f := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨ht, hd⟩ := ih k (fun a ha => h a (by simp [ha]))
      have hx := h x (by simp)
      simp [Nat.succ_mul, List.take_append, List.drop_append, hx, ht, hd]


/-- An unfinished fingerprint stops within the next real node, or in the unchanged suffix. -/
private theorem EndpointTransport_next_part (S : List ParseTree) (tail : List Leaf) {q w d : ℕ} (hq : q<S.length)
    (hd : d ≤ w) (hw : ∀ t∈S, t.leaves.length=w) :
    ((leavesOf S++tail).drop (q*w)).take d = S[q].leaves.take d := by
  have hl : q*w ≤ (leavesOf S).length := by
    rw [leavesOf,flat_length _ _ w hw]
    exact Nat.mul_le_mul_right _ hq.le
  have hh := (flat_take_drop ParseTree.leaves S w q hw).2
  rw [List.drop_append, Nat.sub_eq_zero_of_le hl,List.drop_zero,leavesOf,hh,
    ← List.getElem_cons_drop hq,List.flatMap_cons,List.append_assoc]
  apply List.take_append_of_le_length
  rwa [hw _ (List.getElem_mem hq)]

theorem expanded_width (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (hw : ∀ t∈S, t.leaves.length=w) : ∀ t∈expand S r (.padding i w), t.leaves.length=w := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using hw _ (List.getElem_mem ha)
  · simp [ParseTree.leaves]

/-- At the mapped boundary, the same next d leaves are visible and the erased prefixes end
at the same raw position. The suffix after the last completed node may have arbitrary length. -/
theorem endpoint_transport (S : List ParseTree) (r : ℕ→ℕ) (hr : StrictMono r) (h0 : r 0=0)
    (tail : List Leaf) (i w q d : ℕ) (hq : q ≤ S.length) (hd : d ≤ w)
    (hw : ∀ t∈S, t.leaves.length=w) :
    let H:=expand S r (.padding i w)
    let X:=leavesOf S++tail
    let Y:=leavesOf H++tail
    (Y.drop (r q*w)).take d = (X.drop (q*w)).take d ∧
    erase (Y.take (r q*w+d)) .hash = erase (X.take (q*w+d)) .hash := by
  let H:=expand S r (.padding i w)
  have hH := expanded_width S r i w hw
  have hlen : H.length=r S.length := by simp [H,expand]
  have he := eq_or_lt_of_le hq
  have hh : ((leavesOf H++tail).drop (r q*w)).take d=((leavesOf S++tail).drop (q*w)).take d := by
    rcases he with rfl|h
    · have lS : (leavesOf S).length=S.length*w := flat_length _ _ _ hw
      have lH : (leavesOf H).length=r S.length*w := (flat_length _ _ _ hH).trans (by rw [hlen])
      rw [← lH,← lS,List.drop_left,List.drop_left]
    · have hq' : r q<H.length := (hr h).trans_eq hlen.symm
      rw [EndpointTransport_next_part H tail hq' hd hH,EndpointTransport_next_part S tail h hd hw]
      have hc := expand_eq S r (.padding i w) hr h
      change H.getD (r q) (.padding i w) = S.getD q (.padding i w) at hc
      have hx : H[r q]=S[q] := by
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
          List.getElem?_eq_getElem hq',Option.getD_some] using hc
      rw [hx]
  have pre (G : List ParseTree) (k : ℕ) (hk : k ≤ G.length) (hg : ∀ t∈G,t.leaves.length=w) :
      (leavesOf G++tail).take (k*w)=leavesOf (G.take k) := by
    rw [List.take_append_of_le_length]
    · exact (flat_take_drop _ G w k hg).1
    · change k*w ≤ (G.flatMap ParseTree.leaves).length
      rw [flat_length _ _ _ hg]; exact Nat.mul_le_mul_right w hk
  refine ⟨hh,?_⟩
  change erase ((leavesOf H++tail).take (r q*w+d)) _ = erase ((leavesOf S++tail).take (q*w+d)) _
  rw [List.take_add,List.take_add,hh,pre S q hq hw,pre H (r q) ((hr.monotone hq).trans_eq hlen.symm) hH]
  simpa only [erase,List.filter_append] using congrArg (· ++ erase (((leavesOf S++tail).drop (q*w)).take d) .hash)
    (erased_prefix S r hr h0 i w q hq)

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

def chunks {A B : Type*} (f : List A → B) (S : List A) (g : ℕ) : List B :=
  (List.range (S.length/g)).map fun j => f (slice S (j*g) ((j+1)*g))

private theorem FullGroups_slice_of_slice {A : Type*} (S : List A) (a n i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
    slice (slice S a (a+n)) i j=slice S (a+i) (a+j) := by
  simp only [slice,Nat.add_sub_cancel_left,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

private theorem FullGroups_window {A : Type*} (P T : List A) (p t n : ℕ)
    (h : slice P p (p+n)=slice T t (t+n)) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
    slice P (p+i) (p+j)=slice T (t+i) (t+j) := by
  simpa only [FullGroups_slice_of_slice _ _ _ _ _ hi hj] using congrArg (fun s => slice s i j) h

/-- An aligned copy of the padded pattern suffix yields the same complete parent groups
and the same residual following those groups. -/
theorem groups_and_remainder {A B : Type*} (f : List A → B) (P T : List A) (g k : ℕ)
    (hg : 0<g) (hfirst : g ≤ P.length) (hend : k*g+(P.length-g) ≤ T.length)
    (heq : slice P g P.length=slice T (k*g) (k*g+(P.length-g))) :
    let m:=P.length/g-1
    slice (chunks f P g) 1 (1+m)=slice (chunks f T g) k (k+m) ∧
    slice P ((m+1)*g) P.length=slice T ((k+m)*g) (k*g+(P.length-g)) := by
  let m:=P.length/g-1
  let n:=P.length-g
  have hq : 1 ≤ P.length/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa using hfirst)
  have hp : (m+1)*g ≤ P.length := by dsimp [m]; rw [Nat.sub_add_cancel hq]; exact Nat.div_mul_le_self _ _
  have hp' : m*g ≤ n := by dsimp [n]; rw [Nat.add_mul,one_mul] at hp; omega
  have ht : k+m ≤ T.length/g := (Nat.le_div_iff_mul_le hg).mpr (by rw [Nat.add_mul]; dsimp [n] at hp'; omega)
  have hen : g+n=P.length := by dsimp [n]; omega
  have hs : slice P g (g+n)=slice T (k*g) (k*g+n) := by simpa only [hen] using heq
  have clen (S : List A) : (chunks f S g).length=S.length/g := by simp [chunks]
  have lenP : (slice (chunks f P g) 1 (1+m)).length=m := by simp [slice,clen,m]
  have lenT : (slice (chunks f T g) k (k+m)).length=m := by simp [slice,clen]; omega
  change _ ∧ slice P ((m+1)*g) P.length=slice T ((k+m)*g) (k*g+n)
  constructor
  · apply List.ext_getElem (lenP.trans lenT.symm)
    intro j hj _
    have hjs : j+1 ≤ m := by rw [lenP] at hj; omega
    have e := FullGroups_window P T g (k*g) n hs (j*g) ((j+1)*g)
      (by rw [Nat.add_mul,one_mul]; omega) ((Nat.mul_le_mul_right g hjs).trans hp')
    simp only [slice,List.getElem_take,List.getElem_drop,chunks,List.getElem_map,List.getElem_range]
    apply congrArg f
    convert e using 1 <;> first | rfl | congr 1 <;> ring
  · have e := FullGroups_window P T g (k*g) n hs (m*g) n hp' le_rfl
    rw [hen] at e
    convert e using 1 <;> first | rfl | congr 1 <;> ring

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

theorem chunk_cover {A : Type*} (S : List A) (g : ℕ) :
    (chunks id S g).flatten ++ slice S ((S.length/g)*g) S.length = S := by
  have aux (q : ℕ) : ((List.range q).map (fun j => slice S (j*g) ((j+1)*g))).flatten=S.take (q*g) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact (prefix_split S _ _ (Nat.mul_le_mul_right _ (by omega))).symm
  change ((List.range _).map _).flatten ++ _=_
  simp only [id_eq]
  rw [aux]
  have tail : slice S ((S.length/g)*g) S.length=S.drop ((S.length/g)*g) := List.take_of_length_le (by simp)
  rw [tail,List.take_append_drop]

theorem parent_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (zs : List (Bool×ParseTree)) :
    (parentNode F i u v c zs).leaves=leavesOf (zs.map Prod.snd) := by
  change ParseTree.leavesChildren zs=_
  induction zs with
  | nil => rfl
  | cons p zs ih => cases p; simp [ParseTree.leavesChildren,leavesOf] at *; exact ih

theorem covered_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (Z : List (Bool×ParseTree)) :
    let g:=c+2
    leavesOf (chunks (parentNode F i u v c) Z g) ++ leavesOf ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd) =
      leavesOf (Z.map Prod.snd) := by
  let g:=c+2
  let C:=chunks id Z g
  let R:=slice Z ((Z.length/g)*g) Z.length
  have cover : C.flatten++R=Z := chunk_cover Z g
  have he (cs : List (List (Bool×ParseTree))) :
      leavesOf (cs.map (parentNode F i u v c))=leavesOf (cs.flatten.map Prod.snd) := by
    induction cs with
    | nil => rfl
    | cons x xs ih =>
      change (parentNode F i u v c x).leaves ++ leavesOf (xs.map (parentNode F i u v c))=_
      rw [parent_leaves,ih,List.flatten_cons,List.map_append,leaves_append]
  have hmap : chunks (parentNode F i u v c) Z g=C.map (parentNode F i u v c) := by simp [C,chunks,List.map_map]
  change leavesOf (chunks _ Z g) ++ leavesOf (R.map Prod.snd)=_
  rw [hmap,he,← leaves_append,← List.map_append,cover]

theorem grouped_width (F : GroupHash) (i : ℕ) (u v : Label) (c w : ℕ) (Z : List (Bool×ParseTree))
    (hw : ∀ z∈Z, z.2.leaves.length=w) :
    ∀ t∈chunks (parentNode F i u v c) Z (c+2), t.leaves.length=w*(c+2) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_range] at hj
  let g:=c+2
  have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  have hl : G.length=g := by
    simp only [G,slice,List.length_take,List.length_drop]
    rw [Nat.add_mul,one_mul] at *
    omega
  change (parentNode F i u v c G).leaves.length=_
  rw [parent_leaves,leavesOf,flat_length _ _ w]
  · rw [List.length_map,hl,Nat.mul_comm]
  · intro t hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact hw _ (List.mem_of_mem_drop (List.mem_of_mem_take hz))

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

private theorem PadGeometry_trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem PadGeometry_slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem PadGeometry_slice_local {α : Type*} (S : List α) {x y p e : ℕ} (hp : x ≤ p)
    (hpe : p ≤ e) (he : e ≤ y) :
    slice (slice S x y) (p-x) (e-x) = slice S p e := by
  simp only [slice, List.drop_take, List.drop_drop, List.take_take]
  rw [show x+(p-x) = p by omega, show min ((e-x)-(p-x)) ((y-x)-(p-x)) = e-p by omega]

private theorem PadGeometry_slices_join {α : Type*} (S : List α) {p a e : ℕ} (hp : p ≤ a) (he : a ≤ e) :
    slice S p a ++ slice S a e = slice S p e := by
  unfold slice
  conv_rhs => rw [show e-p = (a-p)+(e-a) by omega, List.take_add, List.drop_drop]
  rw [show p+(a-p) = a by omega]

private theorem PadGeometry_take_slice {α : Type*} (S : List α) {p y e : ℕ} (he : y ≤ e) :
    (slice S p e).take (y-p) = slice S p y := by
  simp only [slice, List.take_take]
  congr 1
  omega

private structure Valid {α : Type*} (S : List α) (u v : α) (c p : ℕ) (xs : List ℕ) : Prop where
  sep : xs.Pairwise (fun a b => a+c+1 ≤ b)
  at_pos : ∀ a ∈ xs, p ≤ a ∧ a+c+1 ≤ S.length ∧ slice S a (a+c+1) = List.replicate c u ++ [v]

private theorem PadGeometry_valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : Valid S u v c p (a::xs)) : Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem PadGeometry_valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => PadGeometry_trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private def PadGeometry_piece {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) : List α :=
  let X := slice S p a
  X ++ List.replicate c u ++ [v] ++ List.replicate (padCount c X.length) hash

private def PadGeometry_marks (n : ℕ) : List Bool := List.replicate (n-1) false ++ [true]

private theorem PadGeometry_piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (PadGeometry_piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [PadGeometry_piece, PadGeometry_slice_len S ha]; omega

private theorem PadGeometry_marks_len {n : ℕ} (hn : 0 < n) : (PadGeometry_marks n).length = n := by simp [PadGeometry_marks]; omega

/- Recreate the part of the parse ending at y from just the triggers that finish by y. -/

private theorem PadGeometry_loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,PadGeometry_slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (PadGeometry_valid_tail hv) he
    let Y:=PadGeometry_piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := PadGeometry_piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (PadGeometry_marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,PadGeometry_marks_len (show 0<Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := PadGeometry_loop_lengths S u v z c 0 _ (PadGeometry_valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem PadGeometry_prefix_eq {G : Type*} {a b n j : ℕ} (hj : j≤n)
    (s t : List G) (he : slice s a (a+n)=slice t b (b+n)) :
    slice s a (a+j)=slice t b (b+j) := by
  have h := congrArg (List.take j) he
  simpa [slice,List.take_take,Nat.min_eq_left hj,Nat.min_eq_right hj] using h

theorem relative_rho {α : Type*} [DecidableEq α] (X Y : List α) (A C : List Bool)
    (u v z : α) (c a b n : ℕ) (hne : u≠v) (hc : 0<c) (hzX : z∉X) (hzY : z∉Y)
    (hA : A.length=X.length+1) (hC : C.length=Y.length+1)
    (ha : c+1 ≤ a) (hb : c+1 ≤ b) (haL : a+n ≤ X.length) (hbL : b+n ≤ Y.length)
    (hX : slice X a (a+n)=slice Y b (b+n)) (hB : slice A a (a+n)=slice C b (b+n))
    (hU : slice X (a-c-1) a=List.replicate c u++[v]) (hV : slice Y (b-c-1) b=List.replicate c u++[v])
    (hact : A.getD (a-c-1) false=true) (hact' : C.getD (b-c-1) false=true) :
    ∀ j ≤ n, padRho X A u c v (a+j)-padRho X A u c v a =
      padRho Y C u c v (b+j)-padRho Y C u c v b := by
  intro j hj
  have h := (ExactPatternStream.lemma_4_7 X Y A C u v z c hne hc hzX hzY hA hC
    a (a+j) b (b+j) ha (by omega) (by omega) hb (by omega) (by omega)
    (PadGeometry_prefix_eq hj _ _ hX) (PadGeometry_prefix_eq hj _ _ hB) hU hV hact hact').1
  have hx := (rho_strict X A u c v).monotone (show a+j ≤ X.length by omega)
  have hy := (rho_strict Y C u c v).monotone (show b+j ≤ Y.length by omega)
  rw [← (pad_sizes X A u v z c hne).1] at hx
  rw [← (pad_sizes Y C u v z c hne).1] at hy
  simpa only [PadGeometry_slice_len _ hx,PadGeometry_slice_len _ hy] using congrArg List.length h

private theorem PadGeometry_shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

/- Split just after the chosen active trigger and its padding. The annotation at that
   boundary is true. All padding before it contributes the same additive offset to both ends. -/
private theorem PadGeometry_split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := PadGeometry_piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := PadGeometry_piece_len S u v hash c p z (by omega)
    have hvalid := PadGeometry_valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := PadGeometry_shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, PadGeometry_marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change PadGeometry_marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, PadGeometry_marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega


private theorem PadGeometry_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem PadGeometry_trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := PadGeometry_valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,PadGeometry_shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert PadGeometry_piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (PadGeometry_piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := PadGeometry_valid_triggers S A u v c hne
  have hdiv := PadGeometry_trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := PadGeometry_split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]


private theorem PadGeometry_piece_original {α : Type*} (S : List α) (u v z : α) (c p a : ℕ)
    (hp : p≤a) (hend : a+c+1≤S.length) (word : slice S a (a+c+1)=List.replicate c u++[v]) :
    PadGeometry_piece S u v z c p a=slice S p (a+c+1)++List.replicate (padCount c (a-p)) z := by
  dsimp only [PadGeometry_piece]
  rw [PadGeometry_slice_len S (by omega : a≤S.length),←PadGeometry_slices_join S hp (show a≤a+c+1 by omega),word]
  simp [List.append_assoc]

private theorem PadGeometry_loop_copy {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : Valid S u v c p xs) (k : ℕ) (hp : p≤k) (hk : k<S.length) :
    (padLoop S u c v z p xs).1.getD (k-p+padShift c k p xs) z = S.getD k z := by
  induction xs generalizing p with
  | nil =>
    have hidx : k-p<(slice S p S.length).length := by simp [slice]; omega
    simpa [padLoop,padShift,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
      show k-p<S.length-p by omega,show p+(k-p)=k by omega]
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    let e:=a+c+1
    let Y:=PadGeometry_piece S u v z c p a
    let R:= (padLoop S u c v z e xs).1
    have hs : Y=slice S p e++List.replicate (padCount c (a-p)) z := PadGeometry_piece_original S u v z c p a hpa hen hw
    have hl : Y.length=e-p+padCount c (a-p) := by rw [hs,List.length_append,PadGeometry_slice_len S hen,List.length_replicate]
    change (Y++R).getD (k-p+padShift c k p (a::xs)) z=_
    by_cases hek : e≤k
    · rw [padShift,if_pos hek]
      have hpos : k-p+(padCount c (a-p)+padShift c k e xs)=Y.length+(k-e+padShift c k e xs) := by
        dsimp [e] at *; omega
      rw [hpos]
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ih e (PadGeometry_valid_tail hv) hek
    · rw [padShift,if_neg hek,Nat.add_zero,hs,List.append_assoc]
      have hi : k-p<(slice S p e).length := by rw [PadGeometry_slice_len S hen]; dsimp [e] at *; omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk]
      simp [slice,show p+(k-p)=k by omega]

private theorem PadGeometry_loop_erase {α : Type*} [DecidableEq α] (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : Valid S u v c p xs) :
    erase (padLoop S u c v z p xs).1 z=erase (slice S p S.length) z := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    change erase (PadGeometry_piece S u v z c p a++_) z=_
    rw [PadGeometry_piece_original S u v z c p a hpa hen hw,←PadGeometry_slices_join S (show p≤a+c+1 by omega) hen]
    have hh:=ih (a+c+1) (PadGeometry_valid_tail hv)
    simpa [erase,List.filter_append,List.filter_replicate] using congrArg (erase (slice S p (a+c+1)) z ++ ·) hh

theorem copied_symbol {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c k : ℕ) (hne : u≠v) (hk : k<S.length) :
    (pad S A u c v z).1.getD (padRho S A u c v k) z=S.getD k z := by
  simpa only [pad,padRho,Nat.sub_zero] using PadGeometry_loop_copy S u v z c 0 _ (PadGeometry_valid_triggers S A u v c hne) k (Nat.zero_le _) hk

theorem unpad_symbols {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c : ℕ) (hne : u≠v) (hz : z∉S) : erase (pad S A u c v z).1 z=S := by
  have hs : erase S z=S := List.filter_eq_self.mpr (fun y hy => by simpa using (show y≠z by rintro rfl; contradiction))
  simpa [pad,slice,hs] using PadGeometry_loop_erase S u v z c 0 _ (PadGeometry_valid_triggers S A u v c hne)

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

def nodeAnn : ParseTree → Bool
  | .base _ a => a
  | .padding _ _ => false
  | .node _ a _ => a

structure Shape (w : ℕ) (S : List ParseTree) (A : List Bool) (stack : List ParseTree) : Prop where
  annotationSize : A.length=S.length+1
  annotated : ∀ j (hj : j<S.length), A.getD j false=nodeAnn S[j]
  noMarkers : ∀ i, Label.marker i∉labels S
  width : ∀ t∈S, t.leaves.length=w
  remainder : (leavesOf stack).length<w

def paddedNodes (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  expand S (padRho (labels S) A u c v) (.padding i w)
def paddedBits (S : List ParseTree) (A : List Bool) (i : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  (pad (labels S) A u c v (.marker i)).2
def payload (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  (paddedBits S A i u c v).zip (paddedNodes S A i w u c v)
def groupedBits (C : List Bool) (q g : ℕ) := (List.range (q+1)).map (fun j => C.getD (j*g) false)
def tailNodes (Z : List (Bool×ParseTree)) (g : ℕ) :=
  (slice Z ((Z.length/g)*g) Z.length).map Prod.snd

theorem payload_spec (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (hne : u≠v) :
    let H:=paddedNodes S A i w u c v
    let C:=paddedBits S A i u c v
    let Z:=payload S A i w u c v
    C.length=H.length+1 ∧ Z.length=H.length ∧ Z.map Prod.snd=H := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  have hz := pad_sizes (labels S) A u v (.marker i) c hne
  have hh : C.length=H.length+1 := by
    change (pad _ _ _ _ _ _).2.length=(expand S _ _).length+1
    rw [hz.2,hz.1]; simp [expand,labels]
  refine ⟨hh,?_,?_⟩
  · change (C.zip H).length=H.length; simp [hh]
  · change (C.zip H).map Prod.snd=H
    simp [List.map_snd_zip,hh]

theorem groups_shape (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (stack : List ParseTree) (hne : u≠v) (h : Shape w S A stack) :
    let G:=padGroup F i w u c v S A
    Shape (w*(c+2)) G.2.2.2.2.1 G.2.2.2.2.2.1 (G.2.2.2.2.2.2++stack) := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  let q:=Z.length/g
  let R:=tailNodes Z g
  let par:=parentNode F i u v c
  have hwH : ∀ t∈H, t.leaves.length=w := expanded_width S _ i w h.width
  obtain ⟨hC,hZ,_⟩ := payload_spec S A i w u c v hne
  change C.length=H.length+1 at hC
  change Z.length=H.length at hZ
  have hwZ : ∀ z∈Z, z.2.leaves.length=w := fun z hz => hwH _ (List.of_mem_zip hz).2
  change Shape (w*g) (chunks par Z g) (groupedBits C q g) (R++stack)
  constructor
  · simp [chunks,groupedBits,q]
  · intro j hj
    have hj' : j<q := by simpa [chunks,q] using hj
    have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj').trans (Nat.div_mul_le_self _ _)
    have hg : 0<g := by dsimp [g]; omega
    have hstart : j*g<Z.length := by rw [Nat.add_mul,one_mul] at he; omega
    have hs : (slice Z (j*g) ((j+1)*g)).head?=some Z[j*g] := by
      simp [slice,Nat.add_mul,List.head?_take,List.head?_drop,hg.ne',List.getElem?_eq_getElem hstart]
    have hget : (groupedBits C q g).getD j false=C.getD (j*g) false := by
      simp [groupedBits,List.getD_eq_getElem?_getD,show j<q+1 by omega]
    rw [hget]
    simp only [chunks,List.getElem_map,List.getElem_range,par,parentNode,nodeAnn,hs,Option.map_some,Option.getD_some]
    have hpos : j*g<C.length := by omega
    simp [Z,payload,C,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hpos]
  · intro j hj
    obtain ⟨t,hh,he⟩ := List.mem_map.mp hj
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    simp [par,parentNode,ParseTree.label] at he
  · exact grouped_width F i u v c w Z hwZ
  · have hlen : R.length=Z.length%g := by
      simp [R,tailNodes,slice,Nat.mod_eq_sub_div_mul]
    have hwr : (leavesOf R).length=R.length*w := flat_length _ _ _ (by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact hwZ _ (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
    rw [leaves_append,List.length_append,hwr,hlen,Nat.mul_comm w g]
    have hmod := Nat.mod_lt Z.length (show 0<g by dsimp [g]; omega)
    have lim := Nat.mul_le_mul_right w hmod
    rw [Nat.succ_mul] at lim
    have ht := h.remainder
    omega

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81ResidualProof
open ExactPatternStream

/- The group-product and padding estimates below are from the checked proof of Lemma 4.16.
The public statement of that lemma quantifies its constant existentially. Here the residual
probability estimate uses the explicit polynomial bound from that proof. -/
/- A trigger ends in v. A second trigger starting inside it would put u at
   that same position. This is Observation 4.2 in the paper. -/
theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem HierarchySize_padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem HierarchySize_shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := HierarchySize_padCount_le c (x - prev)
    omega

private theorem HierarchySize_padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := HierarchySize_shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

/- Read off the run starting at the second label. Its maximality guarantees
   that the next label differs, so it is a valid trigger. -/
private theorem HierarchySize_run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := HierarchySize_run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

/- The number of parents times the group size is at most the padded length,
   even when the annotation array is shorter than the list of expanded nodes. -/
theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := HierarchySize_padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

/- If g ≥ 3 and g q  ≤  2 p, then g q³  ≤  p³ since 8  ≤  g².
   This makes the cubic potential telescope without an estimate for h. -/
private theorem HierarchySize_cubic_step (g p q : ℕ) (hg : 3  ≤  g) (hgp : g  ≤  p) (hq : g * q  ≤  2 * p) :
    g * (max 1 q) ^ 3  ≤  (max 1 p) ^ 3 := by
  have hm : g * max 1 q  ≤  2 * max 1 p := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h, Nat.mul_one]; omega
    · rw [max_eq_right h]; omega
  have hc := Nat.pow_le_pow_left hm 3
  have hg₂ : 8  ≤  g ^ 2 := by nlinarith [Nat.mul_le_mul hg hg]
  apply Nat.le_of_mul_le_mul_left (c := g ^ 2) _ (by positivity)
  calc
    g ^ 2 * (g * max 1 q ^ 3) = (g * max 1 q) ^ 3 := by ring
    _  ≤  (2 * max 1 p) ^ 3 := hc
    _ = 8 * max 1 p ^ 3 := by ring
    _  ≤  g ^ 2 * max 1 p ^ 3 := Nat.mul_le_mul_right _ hg₂

private def HierarchySize_groupProduct (B : List Level) : ℕ :=
  ∏ j ∈ Finset.range (topIndex B), ((lvl B j).c + 2)

private theorem HierarchySize_groupProduct_single (l : Level) : HierarchySize_groupProduct [l] = 1 := by
  simp [HierarchySize_groupProduct, topIndex]

private theorem HierarchySize_groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    HierarchySize_groupProduct (l :: B) = (l.c + 2) * HierarchySize_groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [HierarchySize_groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem HierarchySize_groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    HierarchySize_groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT)  ≤  (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [HierarchySize_groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply HierarchySize_cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv


theorem group_sizes_product (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (∏ i ∈ Finset.range (topIndex B), ((lvl B i).c+2)) ≤ (P.length+1)^3 := by
  have hb := HierarchySize_groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  simpa [HierarchySize_groupProduct,build,Nat.max_eq_right] using hb

theorem height_pow (F : GroupHash) (P T : List ℕ) :
    2 ^ topIndex (build F P T)  ≤  (P.length+1)^3 := by
  let B := build F P T
  have lo : 2^topIndex B  ≤  HierarchySize_groupProduct B := by
    calc
      _ = ∏ _i ∈ Finset.range (topIndex B), (2:ℕ) := by simp
      _  ≤  _ := Finset.prod_le_prod' (fun i _ => show 2 ≤ (lvl B i).c+2 by omega)
  have hb := HierarchySize_groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  exact lo.trans (by simpa [B,build,Nat.max_eq_right] using hb)

private theorem HierarchySize_text_nodes_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    ∀ j, let B := buildFrom F fuel i w P AP T AT RP RT sP sT
      j<B.length → (lvl B j).T.length ≤ T.length := by
  intro j
  dsimp only
  induction fuel generalizing j i w P AP T AT RP RT sP sT with
  | zero =>
    intro hj
    have hj' : j=0 := by simpa [buildFrom] using hj
    subst j
    exact le_rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · intro hj
      have he : j=0 := by simpa using hj
      subst j
      exact le_rfl
    · intro hj
      have he : j=0 := by simpa using hj
      subst j
      exact le_rfl
    · cases j with
      | zero => intro; exact le_rfl
      | succ j =>
        intro h
        simp only [List.length_cons,Nat.add_lt_add_iff_right] at h
        have hh := ih _ _ _ _ _ _ _ _ _ _ j h
        apply hh.trans
        obtain ⟨_,_,huv⟩ := trigger_parameters (labels P) h₁ h₂
        have hh' := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ T AT huv
        nlinarith

theorem text_nodes (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).T.length  ≤  T.length := by
  let B := build F P T
  have hB : B ≠ [] := by dsimp [B,build]; apply buildFrom_ne_nil
  have h : topIndex B<B.length := by
    have := List.length_pos_iff.mpr hB
    dsimp [topIndex]; omega
  simpa [B,build] using HierarchySize_text_nodes_aux F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] [] (topIndex B) h

end ExactPatternStream.Formal81ResidualProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

private theorem ActiveTrigger_run_prefix (s : List Label) (u : Label) :
    s.take (s.takeWhile (· = u)).length=List.replicate (s.takeWhile (· = u)).length u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a=u
    · subst a; simp [List.takeWhile_cons,List.replicate_succ,ih]
    · simp [List.takeWhile_cons,he]

theorem run_word (s : List Label) (u : Label) (c : ℕ) (hc : runLength s u=c) (hv : c+2 ≤ s.length) :
    slice s 1 (c+2)=List.replicate c u++[s.getD (c+1) default] := by
  let X:=s.drop 1
  have hp := ActiveTrigger_run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c<X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1<s.length by omega),Nat.add_comm]

theorem first_trigger_image (S : List Label) (A : List Bool) (u v : Label) (c : ℕ)
    (ha : 1∈trigOcc S A u c v) (h0 : A.getD 0 false=false) :
    padRho S A u c v (c+2)=c+2 := by
  let U:=trigOcc S A u c v
  have hsort : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have hzero : 0∉U := by
    intro hz
    have h := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    change A.getD 0 false=true at h
    rw [h0] at h
    contradiction
  change 1∈U at ha
  unfold padRho
  change c+2+padShift c (c+2) 0 U=_
  cases he : U with
  | nil => rw [he] at ha; simp at ha
  | cons x xs =>
    rw [he] at ha hsort hzero
    have h1 : x=1 := by
      rcases List.mem_cons.mp ha with h|h
      · omega
      · have := (List.pairwise_cons.mp hsort).1 _ h
        have hx : x≠0 := by rintro rfl; exact hzero (.head _)
        omega
    subst x
    have hb : ∀ z∈xs, 1<z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

theorem trigger_of_match (P T : List Label) (A C : List Bool) (u v : Label) (c x : ℕ)
    (hword : slice P 1 (c+2)=List.replicate c u++[v]) (hg : c+2 ≤ P.length)
    (ha : A.getD 1 false=true) (ht : C.getD x false=true)
    (hx : x+(P.length-1) ≤ T.length)
    (he : slice P 1 P.length=slice T x (x+(P.length-1))) :
    1∈trigOcc P A u c v ∧ x∈trigOcc T C u c v := by
  have h := congrArg (List.take (c+1)) he
  have hp : c+1 ≤ P.length-1 := by omega
  have hh : slice T x (x+c+1)=slice P 1 (c+2) := by
    simpa [slice,List.take_take,Nat.min_eq_left hp,Nat.min_eq_right hp,Nat.add_assoc] using h.symm
  simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨⟨by omega,?_,ha⟩,⟨by omega,hh.trans hword,ht⟩⟩
  simpa [show 1+c+1=c+2 by omega] using hword

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

def forestWeight (S : List ParseTree) := wt (leavesOf S)

theorem wt_add (L R : List Leaf) : wt (L++R)=wt L+wt R := by simp [wt]

theorem forest_append (S T : List ParseTree) : forestWeight (S++T)=forestWeight S+forestWeight T := by
  rw [forestWeight,leaves_append,wt_add]; rfl

private theorem TriggerWeight_wt_erase (S : List Leaf) : wt (erase S .hash)=wt S := by
  induction S with
  | nil => rfl
  | cons a s ih => cases a <;> simpa [wt,erase,List.filter_cons] using ih

private theorem TriggerWeight_first_chunk (F : GroupHash) (i c : ℕ) (u v : Label) (Z : List (Bool×ParseTree))
    (h : c+2≤Z.length) :
    leavesOf ((chunks (parentNode F i u v c) Z (c+2)).take 1)=leavesOf ((Z.take (c+2)).map Prod.snd) := by
  let f:=parentNode F i u v c
  have hq : 1≤Z.length/(c+2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using h)
  have e : (List.range (Z.length/(c+2))).take 1=[0] := by
    apply List.ext_getElem (by simp; omega)
    intro j hj _
    simp at hj
    have hj0 : j=0 := by omega
    subst j; simp
  change leavesOf ((List.map _ (List.range (Z.length/(c+2)))).take 1)=_
  rw [← List.map_take,e]
  simpa [leavesOf,slice] using parent_leaves F i u v c (Z.take (c+2))

/-- The unconsumed pattern weight lost in a grouping step equals the trigger's raw weight. -/
theorem grouping_weight (F : GroupHash) (i w c : ℕ) (u v : Label) (P : List ParseTree)
    (A : List Bool) (stack : List ParseTree) (hne : u≠v) (hg : c+2≤P.length)
    (hfirst : padRho (labels P) A u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v P A
    forestWeight (G.2.2.2.2.1.drop 1 ++ (G.2.2.2.2.2.2++stack)) +
      forestWeight (slice P 1 (c+2)) =forestWeight (P.drop 1++stack) := by
  let g:=c+2
  let r:=padRho (labels P) A u c v
  let H:=paddedNodes P A i w u c v
  let Z:=payload P A i w u c v
  let Q:=chunks (parentNode F i u v c) Z g
  let R:=tailNodes Z g
  have hr : StrictMono r := rho_strict ..
  have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels P) A u c v <;> simp [padShift]
  have hz := (payload_spec P A i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  change r g=g at hfirst
  have hh : H.length=r P.length := by simp [H,paddedNodes,expand,r]
  have hlen : g≤Z.length := by
    have := hr.monotone hg
    rw [hfirst,←hh,←hz,List.length_map] at this; exact this
  have weightPrefix (j : ℕ) (hj : j≤P.length) :
      forestWeight (H.take (r j))=forestWeight (P.take j) := by
    have he:=erased_prefix P r hr h0 i w j hj
    simpa only [forestWeight,TriggerWeight_wt_erase,H,paddedNodes,r] using congrArg wt he
  have whole : forestWeight H=forestWeight P := by simpa [←hh] using weightPrefix P.length le_rfl
  have first:=TriggerWeight_first_chunk F i c u v Z hlen
  change leavesOf (Q.take 1)=leavesOf ((Z.take g).map Prod.snd) at first
  rw [List.map_take,hz] at first
  have headWeight : forestWeight (Q.take 1)=forestWeight (P.take g) := by
    change wt (leavesOf (Q.take 1))=_
    rw [first]
    have e:=weightPrefix g hg
    rw [hfirst] at e; exact e
  have allW : forestWeight Q+forestWeight R=forestWeight P := by
    have e:=covered_leaves F i u v c Z
    change leavesOf Q++leavesOf R=leavesOf (Z.map Prod.snd) at e
    rw [hz] at e
    exact (show forestWeight Q+forestWeight R=forestWeight H by simpa [forestWeight,wt_add] using congrArg wt e).trans whole
  have split (S : List ParseTree) : forestWeight (S.take 1)+forestWeight (S.drop 1)=forestWeight S := by
    rw [←forest_append,List.take_append_drop]
  have hpref : forestWeight (P.take g)=forestWeight (P.take 1)+forestWeight (slice P 1 g) := by
    rw [prefix_split P 1 g (by dsimp [g]; omega),forest_append]
  change forestWeight (Q.drop 1++(R++stack))+forestWeight (slice P 1 g)=forestWeight (P.drop 1++stack)
  rw [forest_append,forest_append,forest_append]
  have := split Q
  have := split P
  omega

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
      G.2.2.2.2.2.1.getD 0 false=false ∧ G.2.2.2.2.2.1.getD 1 false=true := by
  let ls:=labels P
  let u:=ls.getD 1 default
  let c:=runLength ls u
  let v:=ls.getD (c+1) default
  let g:=c+2
  let p:=padGroup F i w u c v P A
  let Z:=payload P A i w u c v
  let D:=paddedBits P A i u c v
  obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hs
  change 1 ≤ c at hc
  change g ≤ ls.length at hg
  change u≠v at huv
  have hgs : c+2 ≤ P.length := by simpa [ls,labels,g] using hg
  have hword : slice ls 1 g=List.replicate c u++[v] := run_word ls u c rfl hg
  have htP : 1∈trigOcc ls A u c v := by
    simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by dsimp [g] at hg; omega,by simpa [show 1+c+1=g by dsimp [g]; omega] using hword,h1⟩
  have hstart := first_trigger_image ls A u v c htP h0
  have hactive := (trigger_boundary ls A u v (.marker i) c 1 huv htP).2
  rw [show 1+c+1=c+2 by omega,hstart] at hactive
  have bits : D.getD g false=true := hactive
  have hz : g ≤ Z.length := by
    have hEnd := (payload_spec P A i w u c v huv).2.1
    have hh := (rho_strict ls A u c v).monotone hg
    change padRho ls A u c v g  ≤  padRho ls A u c v ls.length at hh
    rw [hstart] at hh
    simpa [Z,payload,paddedNodes,expand,ls,labels] using hh.trans_eq
      (by simpa [paddedNodes,expand,ls,labels] using hEnd.symm :
        padRho ls A u c v ls.length=(payload P A i w u c v).length)
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0<g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1<Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream Formal81ResidualProof

theorem top_cons (a : Level) (B : List Level) (h : B ≠ []) :
    lvl (a::B) (topIndex (a::B))=lvl B (topIndex B) := by
  cases B with
  | nil => contradiction
  | cons b bs => simp [lvl,topIndex,List.getD]

private def CompletenessEnds_Stops (B : List Level) : Prop :=
  (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi

private theorem CompletenessEnds_stops_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hf : P.length ≤ fuel) : CompletenessEnds_Stops (buildFrom F fuel i w P AP T AT RP RT sP sT) := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero =>
    have hP : P=[] := List.length_eq_zero_iff.mp (by omega)
    subst P; rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · simpa [CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,labels,List.getD] using
        (show 0=P.length-1 by simp only [labels,List.length_map] at h₁; omega)
    · simpa [CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,List.getD,labels] using h₂
    · unfold CompletenessEnds_Stops
      rw [top_cons _ _ (by apply buildFrom_ne_nil)]
      apply ih
      obtain ⟨hc,hspan,huv⟩ := trigger_parameters (labels P) h₁ h₂
      have h := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP huv
      simp only [labels,List.length_map] at hspan
      by_contra! hh
      have ht := Nat.mul_le_mul (by omega : 3≤runLength (labels P) ((labels P).getD 1 default)+2) hh
      omega

theorem terminal_run (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi := by
  apply CompletenessEnds_stops_aux
  simp

/-- These are the three occurrence invariants in the proof of Lemma 5.2. -/
def Tracks (m a : ℕ) (L : Level) (x : ℕ) : Prop :=
  x∈occSet L ∧ L.e x≤L.Tbar.length ∧
    slice L.Tbar ((x+L.mi)*L.w) (L.e x)=L.Res ∧ L.γ (L.e x)=a+m

private theorem CompletenessEnds_map_slice {A C : Type} (f : A → C) (x : List A) (a b : ℕ) :
    slice (x.map f) a b=(slice x a b).map f := by simp [slice]

theorem accept_tracked {β : Type*} [DecidableEq β] (F : GroupHash) (fR : List Leaf → β)
    (P T : List ℕ) (a x : ℕ) (h : let B:=build F P T; Tracks P.length a (lvl B (topIndex B)) x) :
    (a:ℤ)∈matchSet F fR P T := by
  let B := build F P T
  let L := lvl B (topIndex B)
  have hc : L.c=L.mi := terminal_run F P T
  obtain ⟨⟨hx,ha,he⟩,_,hres,hγ⟩ := h
  apply Finset.mem_image.mpr
  refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha,?_,?_⟩,?_⟩
  · change slice (labels L.T) x (x+L.c)=slice (labels L.P) 1 (L.c+1)
    rw [hc]; simpa only [labels,CompletenessEnds_map_slice] using congrArg (List.map ParseTree.label) he
  · apply congrArg fR
    change slice L.Tbar ((x+L.c)*L.w) ((x+L.c)*L.w+L.Res.length)=L.Res
    rw [hc]; exact hres
  · change (L.γ ((x+L.c)*L.w+L.Res.length):ℤ)-P.length=a
    rw [hc]
    change (L.γ (L.e x):ℤ)-P.length=a
    rw [hγ]; omega

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream
open Formal81ResidualProof

private def OccurrenceInduction_First (P T : List ℕ) (L : Level) : Prop :=
  L.P=(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)) ∧
  L.T=T.map (fun a => ParseTree.base (.sym a) true) ∧
  L.AT=List.replicate (T.length+1) true ∧ L.stackP=[] ∧ L.stackT=[] ∧ L.w=1

private theorem OccurrenceInduction_first_level (F : GroupHash) (P T : List ℕ) : OccurrenceInduction_First P T (lvl (build F P T) 0) := by
  unfold build
  rw [buildFrom]
  dsimp only
  split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem initial_track (F : GroupHash) (P T : List ℕ) {a : ℕ} (h : a∈occ P T) :
    Tracks P.length a (lvl (build F P T) 0) a := by
  let L := lvl (build F P T) 0
  obtain ⟨hp,ht,hA,hRP,hRT,hw⟩ := OccurrenceInduction_first_level F P T
  change L.P=_ at hp
  change L.T=_ at ht
  change L.AT=_ at hA
  change L.stackP=[] at hRP
  change L.stackT=[] at hRT
  change L.w=1 at hw
  have he := (Finset.mem_filter.mp h).2
  change slice T a (a+P.length)=P at he
  have hlen := congrArg List.length he
  simp [slice] at hlen
  have ha := (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have hEnd : a+P.length ≤ T.length := by omega
  have hm : L.mi=P.length := by simp [Level.mi,hp]
  have hr : L.Res=[] := by simp [Level.Res,hRP,leavesOf]
  have htbar : L.Tbar=T.map Leaf.sym := by
    have aux (Z : List ℕ) : Z.flatMap (fun a => [Leaf.sym a])=Z.map Leaf.sym := by
      induction Z with | nil => rfl | cons x xs ih => simp [ih]
    simp [aux,Level.Tbar,ht,hRT,leavesOf,List.flatMap_map,Function.comp_def,ParseTree.leaves]
  have he' : L.e a=a+P.length := by simp [Level.e,hm,hw,hr]
  have htlen : L.Tbar.length=T.length := by simp [htbar]
  change Tracks P.length a L a
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · simp [ht]; omega
  · simp [hA,List.getD_eq_getElem?_getD,show a<T.length+1 by omega]
  · have hh : (P.map (fun a => ParseTree.base (.sym a) true)).take P.length=P.map (fun a => ParseTree.base (.sym a) true) := List.take_of_length_le (by simp)
    simpa [hm,ht,hp,slice,hh] using congrArg (List.map (fun a => ParseTree.base (.sym a) true)) he
  · omega
  · simp [he',hm,hw,hr,slice]
  · have htake : min (a+P.length) T.length=a+P.length := Nat.min_eq_left hEnd
    have hf : erase ((T.map Leaf.sym).take (a+P.length)) .hash=(T.map Leaf.sym).take (a+P.length) := by
      apply List.filter_eq_self.mpr
      intro y hy
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
      simp
    simpa [Level.γ,he',htbar,slice,hf,htake]

/-- The only hypothesis is the one-level transport of a tracked genuine occurrence.
Its conclusion is exactly public Lemma 5.2, for all choices of either hash. -/
theorem complete_of_transport (F : GroupHash) (P T : List ℕ)
    (step : let B:=build F P T; ∀ a∈occ P T, ∀ i<topIndex B, ∀ x,
      Tracks P.length a (lvl B i) x → Tracks P.length a (lvl B (i+1)) ((lvl B i).jump x))
    {β : Type*} [DecidableEq β] (fR : List Leaf → β) :
    ∀ a∈occ P T, (a:ℤ)∈matchSet F fR P T := by
  let B := build F P T
  intro a ha
  have path (j : ℕ) (hj : j ≤ topIndex B) : ∃ x, Tracks P.length a (lvl B j) x := by
    induction j with
    | zero => exact ⟨a,initial_track F P T ha⟩
    | succ j ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      exact ⟨_,step a ha j (show j<topIndex B by omega) x hx⟩
  obtain ⟨x,hx⟩ := path _ le_rfl
  exact accept_tracked F fR P T a x hx

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

theorem root_shapes (P T : List ℕ) :
    Shape 1 (.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true))
      (false::List.replicate (P.length+1) true) [] ∧
    Shape 1 (T.map (fun a => ParseTree.base (.sym a) true)) (List.replicate (T.length+1) true) [] := by
  constructor
  · constructor
    · simp
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.length_cons,List.length_map,Nat.add_lt_add_iff_right] at hj
        simp [nodeAnn,List.getD,List.getElem?_eq_getElem,show j<P.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|hm
      · rfl
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm; rfl
    · decide
  · constructor
    · simp
    · intro j hj
      simp only [List.length_map] at hj
      simp [nodeAnn,List.getD,show j<T.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl
    · decide

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream Formal81ResidualProof

def BothShapes (L : Level) := Shape L.w L.P L.AP L.stackP ∧ Shape L.w L.T L.AT L.stackT

private theorem ReachableShape_all_shapes (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (hp : Shape w P A sP) (ht : Shape w T C sT) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, BothShapes L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L hL; simp only [buildFrom,List.mem_singleton] at hL; subst L; exact ⟨hp,ht⟩
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with hl hs
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl|hm
      · exact ⟨hp,ht⟩
      · have huv := (trigger_parameters (labels P) hl hs).2.2
        exact ih _ _ _ _ _ _ _ _ _ _ (groups_shape F i w _ _ _ P A sP huv hp)
          (groups_shape F i w _ _ _ T C sT huv ht) L hm

theorem reachable_shape (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤topIndex (build F P T)) :
    BothShapes (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j<B.length := by change j≤B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j ∈ B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  obtain ⟨hp,ht⟩ := root_shapes P T
  exact ReachableShape_all_shapes F _ _ _ _ _ _ _ _ _ _ _ hp ht _ hmem

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

theorem terminal_candidate {β : Type*} [DecidableEq β] (F : GroupHash) (f : List Leaf → β)
    (P T : List ℕ) (a : ℤ)
    (hres : let B:=build F P T; let L:=lvl B (topIndex B)
      ∀ k≤L.T.length, L.AT.getD k false=true →
      slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) →
      f (L.scan k)=f L.Res → L.scan k=L.Res)
    (ha : a∈matchSet F f P T) :
    let B:=build F P T; let L:=lvl B (topIndex B)
    ∃ k∈L.Mi, (L.γ (L.e k):ℤ)-P.length=a := by
  let B:=build F P T
  let L:=lvl B (topIndex B)
  have hc : L.c=L.mi := terminal_run F P T
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp ha
  obtain ⟨hr,act,eqs,hash⟩ := Finset.mem_filter.mp hk
  have hk' : k≤L.T.length := by have := Finset.mem_range.mp hr; exact Nat.lt_succ_iff.mp this
  have hs : L.scan k=L.Res := hres k hk' act eqs hash
  change slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) at eqs
  rw [hc] at eqs
  have hlen := congrArg List.length eqs
  simp [slice,labels,Level.mi] at hlen
  have hfit : k+L.mi≤L.T.length := by unfold Level.mi; omega
  have hw := (reachable_shape F P T _ le_rfl).2.width
  have htlen := flat_length ParseTree.leaves L.T L.w hw
  have hstart : (k+L.mi)*L.w≤L.Tbar.length := by
    have h := Nat.mul_le_mul_right L.w hfit
    simpa [Level.Tbar,leavesOf,List.flatMap_append,htlen] using
      h.trans (Nat.le_add_right _ (leavesOf L.stackT).length)
  change slice L.Tbar ((k+L.c)*L.w) ((k+L.c)*L.w+L.Res.length)=L.Res at hs
  rw [hc] at hs
  have hh := congrArg List.length hs
  simp [slice] at hh
  refine ⟨k,⟨⟨hk',act⟩,eqs,?_,hs⟩,?_⟩
  · change (k+L.mi)*L.w+L.Res.length≤L.Tbar.length; omega
  · change (L.γ ((k+L.c)*L.w+L.Res.length):ℤ)-P.length=a at he
    rw [hc] at he; exact he

theorem initial_candidate (F : GroupHash) (P T : List ℕ) (x : ℕ)
    (hx : x∈(lvl (build F P T) 0).Mi) :
    x∈occ P T ∧ (lvl (build F P T) 0).γ ((lvl (build F P T) 0).e x) = x+P.length := by
  let L:=lvl (build F P T) 0
  have h : L.P=(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)) ∧
      L.T=T.map (fun a => ParseTree.base (.sym a) true) ∧ L.stackP=[] ∧ L.stackT=[] ∧ L.w=1 := by
    unfold L build; rw [buildFrom]; dsimp only; split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨hp,ht,hp',ht',hw⟩ := h
  have hm : L.mi=P.length := by simp [Level.mi,hp]
  obtain ⟨⟨hbound,_⟩,hs,_,_⟩ := hx
  change slice (labels L.T) x (x+L.mi)=slice (labels L.P) 1 (L.mi+1) at hs
  have hraw : (slice T x (x+P.length)).map Label.raw=P.map Label.raw := by
    have hh : (P.map Label.raw).take P.length=P.map Label.raw := List.take_of_length_le (by simp)
    simpa [slice,labels,hm,hp,ht,ParseTree.label,List.map_map,Function.comp_def,hh] using hs
  have he : slice T x (x+P.length)=P := by
    let unraw : Label → ℕ := fun l => match l with | .raw a => a | _ => 0
    simpa [unraw,List.map_map,Function.comp_def] using congrArg (List.map unraw) hraw
  have hlen := congrArg List.length he
  simp [slice] at hlen
  change x≤L.T.length at hbound
  rw [ht,List.length_map] at hbound
  have hfit : x+P.length≤T.length := by omega
  have hok : x∈occ P T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),he⟩
  exact ⟨hok,(initial_track F P T hok).2.2.2⟩

/-- Descend any accepted candidate to the input, preserving its integer start. -/
theorem descend (F : GroupHash) (P T : List ℕ) (a : ℤ)
    (step : let B:=build F P T; ∀ j<topIndex B, ∀ y∈(lvl B (j+1)).Mi,
      ∃ x∈(lvl B j).Mi,(lvl B j).γ ((lvl B j).e x)=(lvl B (j+1)).γ ((lvl B (j+1)).e y))
    (top : let B:=build F P T; let L:=lvl B (topIndex B)
      ∃ k∈L.Mi, (L.γ (L.e k):ℤ)-P.length=a) :
    ∃ x∈occ P T, (x:ℤ)=a := by
  let B:=build F P T
  have down (j : ℕ) (hj : j≤topIndex B) (y : ℕ) (hy : y∈(lvl B j).Mi)
      (he : ((lvl B j).γ ((lvl B j).e y):ℤ)-P.length=a) :
      ∃ x∈occ P T, (x:ℤ)=a := by
    induction j generalizing y with
    | zero =>
      obtain ⟨hok,hγ⟩ := initial_candidate F P T y hy
      change ((lvl (build F P T) 0).γ _ :ℤ)-P.length=a at he
      rw [hγ] at he
      exact ⟨y,hok,by push_cast at he; omega⟩
    | succ j ih =>
      obtain ⟨x,hx,hγ⟩ := step j (show j<topIndex B by omega) y hy
      exact ih (by omega) x hx (by rw [hγ]; exact he)
  obtain ⟨k,hk,he⟩ := top
  exact down _ le_rfl k hk he

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81CompletenessProof
open ExactPatternStream

/-- A whole block of new residual nodes precedes the old residual prefix, even if the
endpoint is in the lower-level text suffix. -/
theorem prepend_residual (S : List ParseTree) (tail : List Leaf) (w a b d : ℕ)
    (hab : a ≤ b) (hb : b ≤ S.length) (hw : ∀ t∈S,t.leaves.length=w) :
    let Y:=leavesOf S++tail
    slice Y (a*w) (b*w+d)=leavesOf (slice S a b) ++ (Y.drop (b*w)).take d := by
  let Y:=leavesOf S++tail
  have habw := Nat.mul_le_mul_right w hab
  have hbw : b*w ≤ (leavesOf S).length := (Nat.mul_le_mul_right w hb).trans_eq
    (flat_length _ _ w hw).symm
  have ha := (flat_take_drop ParseTree.leaves S w a hw).2
  have cut : slice Y (a*w) (b*w)=leavesOf (slice S a b) := by
    unfold slice
    have hp : (b-a)*w  ≤  ((S.drop a).flatMap ParseTree.leaves).length := by
      rw [flat_length _ _ w (fun t ht => hw t (List.mem_of_mem_drop ht)),List.length_drop]
      exact Nat.mul_le_mul_right w (Nat.sub_le_sub_right hb _)
    rw [← Nat.sub_mul]
    change (((leavesOf S++tail).drop (a*w)).take ((b-a)*w))=_
    rw [List.drop_append,Nat.sub_eq_zero_of_le (habw.trans hbw),List.drop_zero]
    change (((S.flatMap ParseTree.leaves).drop (a*w)++tail).take ((b-a)*w))=_
    rw [ha,List.take_append_of_le_length hp]
    exact (flat_take_drop _ _ w (b-a) (fun t ht => hw t (List.mem_of_mem_drop ht))).1
  change slice Y (a*w) (b*w+d)=_
  rw [← cut]
  unfold slice
  rw [show b*w+d-a*w=(b*w-a*w)+d by omega,List.take_add,List.drop_drop,
    show a*w+(b*w-a*w)=b*w by omega]

theorem residual_step (S : List ParseTree) (r : ℕ→ℕ) (hr : StrictMono r) (h0 : r 0=0)
    (tail old : List Leaf) (new : List ParseTree) (i w q a : ℕ) (hq : q ≤ S.length)
    (hd : old.length ≤ w) (hw : ∀ t∈S,t.leaves.length=w)
    (ho : ((leavesOf S++tail).drop (q*w)).take old.length=old)
    (ha : a+new.length=r q)
    (hcopy : slice (expand S r (.padding i w)) a (r q)=new) :
    let H:=expand S r (.padding i w)
    let Y:=leavesOf H++tail
    let endp:=a*w+(leavesOf new++old).length
    endp ≤ Y.length ∧ slice Y (a*w) endp=leavesOf new++old ∧
      erase (Y.take endp) .hash = erase ((leavesOf S++tail).take (q*w+old.length)) .hash := by
  let H:=expand S r (.padding i w)
  have hH := expanded_width S r i w hw
  have hl : (leavesOf new).length=new.length*w := by
    apply flat_length
    intro t ht
    rw [← hcopy] at ht
    exact hH _ (List.mem_of_mem_drop (List.mem_of_mem_take ht))
  have he : a*w+(leavesOf new++old).length=r q*w+old.length := by
    rw [List.length_append,hl,← ha,Nat.add_mul]; omega
  obtain ⟨hnext,hraw⟩ := endpoint_transport S r hr h0 tail i w q old.length hq hd hw
  have hb : r q ≤ H.length := by simpa [H,expand] using hr.monotone hq
  have hpart := prepend_residual H tail w a (r q) old.length (by omega) hb hH
  change slice (leavesOf H++tail) _ _ = leavesOf (slice H _ _) ++ _ at hpart
  rw [hcopy,hnext,ho] at hpart
  have hlen := congrArg List.length hpart
  have hs : r q*w  ≤  (leavesOf H++tail).length := by
    simp only [List.length_append]
    have := (Nat.mul_le_mul_right w hb).trans_eq (flat_length _ _ w hH).symm
    change _  ≤  (leavesOf H).length at this
    omega
  simp only [slice,List.length_take,List.length_drop,List.length_append,hl] at hlen
  dsimp only
  rw [he]
  refine ⟨?_,hpart,hraw⟩
  change r q*w+old.length  ≤  (leavesOf H++tail).length
  rw [← ha,Nat.add_mul] at *
  simp only [List.length_append] at *
  omega

end ExactPatternStream.Formal81CompletenessProof

namespace ExactPatternStream.Formal81WeightProof
open ExactPatternStream
open Formal81ResidualProof

def cost (B : List Level) (j : ℕ) := ∑ i ∈ Finset.range j, Nat.clog 2 ((lvl B i).c+2)

theorem cost_zero (B : List Level) : cost B 0=0 := by simp [cost]

theorem cost_tail (L : Level) (B : List Level) (j : ℕ) :
    cost (L::B) (j+1)=Nat.clog 2 (L.c+2)+cost B j := by
  rw [cost,Finset.sum_range_succ']
  simp [cost,lvl,List.getD,Nat.add_comm]

private theorem WeightBudget_ceil_power (g : ℕ) (hg : 2≤g) : 2^Nat.clog 2 g ≤ g^2 := by
  have hp := Nat.clog_pos (by decide : 1<2) (show 1<g by omega)
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1<g by omega)
  have he : (Nat.clog 2 g).pred+1=Nat.clog 2 g := Nat.succ_pred_eq_of_pos hp
  calc
    _ = 2^(Nat.clog 2 g).pred*2 := by rw [← pow_succ,he]
    _ ≤ g*2 := Nat.mul_le_mul_right _ h.le
    _ ≤ g^2 := by nlinarith

theorem cost_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤P.length) {j : ℕ} (hj : j≤topIndex (seededBuild P T ω)) :
    cost (seededBuild P T ω) j ≤ bigL σ P.length := by
  let F := seededF ω
  let B := seededBuild P T ω
  let g (i : ℕ) := (lvl B i).c+2
  have hg : (∏ i ∈ Finset.range (topIndex B), g i) ≤ (P.length+1)^3 := by
    simpa [g,B,seededBuild,F,rawStr] using (group_sizes_product F (rawStr P) (rawStr T))
  have hprefix : (∏ i ∈ Finset.range j, g i) ≤ ∏ i ∈ Finset.range (topIndex B), g i :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hj) (fun i _ _ => by dsimp [g]; omega)
  have hσ : 1≤σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  let q := Nat.clog 2 (P.length+σ)
  have hm2 : P.length+1≤2^q := (Nat.add_le_add_left hσ _).trans (Nat.le_pow_clog (by decide) _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2 ^ cost B j = ∏ i ∈ Finset.range j, (2:ℕ)^Nat.clog 2 (g i) :=
      (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ i ∈ Finset.range j, g i ^ 2 :=
      Finset.prod_le_prod' (fun i _ => WeightBudget_ceil_power _ (by dsimp [g]; omega))
    _ = (∏ i ∈ Finset.range j, g i)^2 := Finset.prod_pow _ _ _
    _ ≤ ((P.length+1)^3)^2 := Nat.pow_le_pow_left (hprefix.trans hg) _
    _ ≤ ((2^q)^3)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm2 _) _
    _ = 2^(q*6) := by rw [← pow_mul,← pow_mul]
    _ ≤ 2^bigL σ P.length := Nat.pow_le_pow_right (by decide) (by dsimp [q,bigL]; omega)

theorem exp_bound {σ m d : ℕ} (hd : d≤bigL σ m) :
    Real.exp ((d:ℝ)*(2:ℝ)⁻¹^kCnt σ m) ≤ 2 := by
  have h : 4*bigL σ m ≤ 2^kCnt σ m := Nat.le_pow_clog (by decide) _
  have hh : (4:ℝ)*(d:ℝ) ≤ (2:ℝ)^kCnt σ m := by exact_mod_cast ((Nat.mul_le_mul_left 4 hd).trans h)
  have hp : (0:ℝ)<(2:ℝ)^kCnt σ m := by positivity
  have he : (d:ℝ)*(2:ℝ)⁻¹^kCnt σ m ≤ 1/4 := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_iff₀ hp).mpr
    linarith
  exact (Real.exp_le_exp.mpr (he.trans (by linarith [Real.log_two_gt_d9]))).trans_eq
    (Real.exp_log (by norm_num : (0:ℝ)<2))

end ExactPatternStream.Formal81WeightProof

namespace ExactPatternStream.Formal81WeightProof
open ExactPatternStream

def Accurate (σ m d : ℕ) (t : ParseTree) : Prop :=
  let z := cntOf σ m t.label
  IsCounter (kCnt σ m) z ∧ (val z:ℝ)≤wt t.leaves ∧
    (wt t.leaves:ℝ)≤Real.exp ((d:ℝ)*(2:ℝ)⁻¹^kCnt σ m)*(val z:ℝ)

private theorem WeightInvariant_padding_ok (σ m d i w : ℕ) : Accurate σ m d (.padding i w) := by
  simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val]

private theorem WeightInvariant_base_ok (σ m : ℕ) (l : Leaf) (a : Bool) : Accurate σ m 0 (.base l a) := by
  cases l <;> simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val,
     Nat.one_lt_two_pow_iff]

private theorem WeightInvariant_expanded_ok {σ m d : ℕ} (S : List ParseTree) (ρ : ℕ → ℕ) (i w : ℕ)
    (h : ∀ z∈S, Accurate σ m d z) : ∀ z∈expand S ρ (.padding i w), Accurate σ m d z := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact WeightInvariant_padding_ok ..

private theorem WeightInvariant_wt_append (x y : List Leaf) : wt (x++y)=wt x+wt y := by simp [wt]

private theorem WeightInvariant_wt_children (zs : List (Bool×ParseTree)) :
    wt (ParseTree.leavesChildren zs)=(zs.map (fun z => wt z.2.leaves)).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases z
    simp [ParseTree.leavesChildren,WeightInvariant_wt_append,ih]

private theorem WeightInvariant_parent_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤kCnt σ m) (d i c : ℕ)
    (u v : Label) (G : List (Bool×ParseTree)) (hlen : G.length=c+2)
    (h : ∀ z∈G, Accurate σ m d z.2) :
    Accurate σ m (d+Nat.clog 2 (c+2)) (parentNode (seededF ω) i u v c G) := by
  let k := kCnt σ m
  let zs := G.map fun z => cntOf σ m z.2.label
  let xs := G.map fun z => (wt z.2.leaves:ℝ)
  have hz : zs.length=c+2 := by simpa [zs] using hlen
  have hcnt : ∀ z∈zs, IsCounter k z := by
    intro z hmem
    rcases List.mem_map.mp hmem with ⟨a,ha,rfl⟩
    exact (h a ha).1
  have hre : List.Forall₂ (fun z x => (val z:ℝ)≤x ∧ x≤Real.exp ((d:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) zs xs := by
    dsimp [zs,xs]
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun a ha => (h a ha).2
  obtain ⟨_,h7⟩ := ExactPatternStream.lemma_7_5
  obtain ⟨hnorm,_,_,hp⟩ := (h7 k hk).1 zs (by omega) hcnt
  have hs := hp xs ((d:ℝ)*(2:ℝ)⁻¹^k) hre
  have hwt : (wt (parentNode (seededF ω) i u v c G).leaves:ℝ)=xs.sum := by
    change (wt (ParseTree.leavesChildren G):ℝ)=_
    rw [WeightInvariant_wt_children]
    simp [xs,Function.comp_def]
  have hc : cntOf σ m (parentNode (seededF ω) i u v c G).label = sumK k zs := by
    simp [parentNode,seededF,ParseTree.label,cntOf,zs,k,List.map_map,Function.comp_def]
  unfold Accurate
  dsimp only
  rw [hc,hwt]
  refine ⟨hnorm,hs.1,?_⟩
  simpa only [hz,Nat.cast_add,add_mul] using hs.2

theorem parents_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤kCnt σ m) (d i w : ℕ) (u : Label)
    (c : ℕ) (v : Label) (S : List ParseTree) (A : List Bool) (h : ∀ z∈S, Accurate σ m d z) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1, Accurate σ m (d+Nat.clog 2 (c+2)) z := by
  let ls := labels S
  let H := expand S (padRho ls A u c v) (.padding i w)
  let Z := (pad ls A u c v (.marker i)).2.zip H
  let g := c+2
  intro z hz
  change z∈(List.range (Z.length/g)).map (fun j =>
    parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  simp only [List.mem_range] at hj
  have hspan : (j+1)*g≤Z.length :=
    (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  apply WeightInvariant_parent_ok ω hk
  · simp only [slice,List.length_take,List.length_drop]
    dsimp [g] at *
    rw [Nat.add_mul,one_mul] at *
    omega
  · intro y hy
    have hz := List.mem_of_mem_drop (List.mem_of_mem_take hy)
    have hh : y.2∈H := by
      exact (List.of_mem_zip hz).2
    exact WeightInvariant_expanded_ok S _ i w h _ hh

theorem levels_accurate {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤kCnt σ m) (fuel i w d : ℕ)
    (P : List ParseTree) (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hp : ∀ z∈P, Accurate σ m d z) (ht : ∀ z∈T, Accurate σ m d z) :
    let B := buildFrom (seededF ω) fuel i w P AP T AT RP RT sP sT
    ∀ j<B.length, (∀ z∈(lvl B j).P, Accurate σ m (d+cost B j) z) ∧
      ∀ z∈(lvl B j).T, Accurate σ m (d+cost B j) z := by
  dsimp only
  induction fuel generalizing i w d P AP T AT RP RT sP sT with
  | zero =>
    intro j hj
    have hj' : j=0 := by simpa [buildFrom] using hj
    subst j
    simpa [buildFrom,lvl,lastLevel,cost_zero] using And.intro hp ht
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h1 h2
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      cases j with
      | zero => simpa [cost_zero,lvl,List.getD] using And.intro hp ht
      | succ j =>
        simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj
        have hh := ih _ _ _ _ _ _ _ _ _ _ _ (parents_ok ω hk d i w _ _ _ P AP hp)
          (parents_ok ω hk d i w _ _ _ T AT ht) j hj
        simpa only [cost_tail,← Nat.add_assoc,lvl,List.getD,List.getElem?_cons_succ] using hh

theorem initial_ok (σ m : ℕ) (P T : List ℕ) :
    (∀ z∈(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)), Accurate σ m 0 z) ∧
    ∀ z∈T.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
  have h (S : List ℕ) : ∀ z∈S.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact WeightInvariant_base_ok ..
  refine ⟨?_,h T⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact WeightInvariant_base_ok ..
  · exact h P z hz

end ExactPatternStream.Formal81WeightProof

namespace ExactPatternStream.Formal81WeightProof
open ExactPatternStream
open Formal81ResidualProof

theorem comparable {σ : ℕ} (P T : List (Fin σ)) (hm : 1≤P.length) (_hmn : P.length≤T.length)
    (_hn : T.length≤2*P.length) (ω : Seeds σ P.length) :
    let B := seededBuild P T ω
    ∀ i≤topIndex B, ∀ u∈(lvl B i).P, ∀ v∈(lvl B i).T, u.label=v.label →
      (wt u.leaves:ℝ)/2≤(wt v.leaves:ℝ) ∧ (wt v.leaves:ℝ)≤2*(wt u.leaves:ℝ) := by
  let m := P.length
  let B := seededBuild P T ω
  have hσ : 1≤σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hclog : 0<Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  obtain ⟨hp,ht⟩ := initial_ok σ m (rawStr P) (rawStr T)
  have hh := levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _ (false :: List.replicate ((rawStr P).length+1) true) _ (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht
  have hnB : B≠[] := by dsimp [B,seededBuild,build]; apply buildFrom_ne_nil
  dsimp only
  intro i hi u hu v hv he
  have hlt : i<B.length := by
    have hl := List.length_pos_iff.mpr hnB
    change i≤B.length-1 at hi
    omega
  have hraw : ∀ j<B.length,
      (∀ z∈(lvl B j).P, Accurate σ m (cost B j) z) ∧ ∀ z∈(lvl B j).T, Accurate σ m (cost B j) z := by
    simpa only [B,seededBuild,build,m,Nat.zero_add] using hh
  obtain ⟨up,ut⟩ := hraw i hlt
  obtain ⟨_,ulo,uhi⟩ := up u hu
  obtain ⟨_,vlo,vhi⟩ := ut v hv
  have hfac := exp_bound (cost_bound P T ω hm hi)
  rw [he] at ulo uhi
  have hmul := mul_le_mul_of_nonneg_right hfac
    (show (0:ℝ)≤(val (cntOf σ m v.label):ℝ) by positivity)
  constructor <;> linarith

end ExactPatternStream.Formal81WeightProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

def remaining (L : Level) := wt (leavesOf (L.P.drop 1) ++ L.Res)

private theorem CandidateWeight_add_weight (X Y : List Leaf) : wt (X++Y)=wt X+wt Y := by simp [wt]

theorem weight_lists (P T : List ParseTree) (hs : labels P=labels T)
    (hw : ∀ p∈P, ∀ t∈T, p.label=t.label → wt p.leaves ≤ 2*wt t.leaves) :
    wt (leavesOf P) ≤ 2*wt (leavesOf T) := by
  induction P generalizing T with
  | nil => simp [leavesOf,wt]
  | cons p ps ih =>
    cases T with
    | nil => simp [labels] at hs
    | cons t ts =>
      obtain ⟨he,hs'⟩ := List.cons.inj hs
      have ha:=hw p (by simp) t (by simp) he
      have hb:=ih ts hs' (fun p hp t ht => hw p (by simp [hp]) t (by simp [ht]))
      change wt (p.leaves++leavesOf ps)≤2*wt (t.leaves++leavesOf ts)
      rw [CandidateWeight_add_weight,CandidateWeight_add_weight]; omega

theorem candidate_weight {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤P.length) (hmn : P.length≤T.length) (hn : T.length≤2*P.length)
    (j x : ℕ) (hj : j≤topIndex (seededBuild P T ω)) (hx : x∈(lvl (seededBuild P T ω) j).Mi) :
    let L:=lvl (seededBuild P T ω) j
    remaining L ≤ 2*wt (slice L.Tbar (x*L.w) (L.e x)) := by
  let B:=seededBuild P T ω
  let L:=lvl B j
  obtain ⟨⟨hxl,_⟩,he,_,hr⟩:=hx
  change slice (labels L.T) x (x+L.mi)=slice (labels L.P) 1 (L.mi+1) at he
  change x≤L.T.length at hxl
  have hlen:=congrArg List.length he
  simp [slice,labels,Level.mi] at hlen
  have hend : x+L.mi≤L.T.length := by unfold Level.mi; omega
  let U:=slice L.T x (x+L.mi)
  have htake : (L.P.drop 1).take L.mi=L.P.drop 1 := List.take_of_length_le (by simp [Level.mi])
  have hmap : labels (L.P.drop 1)=labels U := by
    have hP : slice L.P 1 (L.mi+1)=L.P.drop 1 := by simpa only [slice,Nat.add_sub_cancel] using htake
    have maps (S : List ParseTree) (i j : ℕ) : slice (labels S) i j=labels (slice S i j) := by simp [slice,labels]
    simpa only [maps,hP,U] using he.symm
  have hw := Formal81WeightProof.comparable P T hm hmn hn ω j hj
  have hh := weight_lists (L.P.drop 1) U hmap (by
    intro p hp t ht heq
    have ht' : t∈L.T := List.mem_of_mem_drop (List.mem_of_mem_take ht)
    have hreal := (hw p (List.mem_of_mem_drop hp) t ht' heq).1
    exact_mod_cast (show (wt p.leaves:ℝ)≤2*(wt t.leaves:ℝ) by linarith))
  have hshape := (reachable_shape (seededF ω) (rawStr P) (rawStr T) j hj).2
  have hpart := prepend_residual L.T (leavesOf L.stackT) L.w x (x+L.mi) L.Res.length (by omega) hend hshape.width
  have htotal : L.Tbar=leavesOf L.T++leavesOf L.stackT := leaves_append ..
  change slice L.Tbar ((x+L.mi)*L.w) ((x+L.mi)*L.w+L.Res.length)=L.Res at hr
  rw [htotal] at hr
  simp only [slice,Nat.add_sub_cancel_left] at hr
  change slice (leavesOf L.T++leavesOf L.stackT) (x*L.w) (L.e x)=leavesOf U++_ at hpart
  rw [hr,←htotal] at hpart
  change remaining L≤2*wt (slice L.Tbar (x*L.w) (L.e x))
  rw [hpart,remaining,CandidateWeight_add_weight,CandidateWeight_add_weight]
  omega

theorem depth_budget {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤P.length)
    (j : ℕ) (hj : j≤topIndex (seededBuild P T ω)) : j≤bigL σ P.length := by
  apply le_trans _ (Formal81WeightProof.cost_bound P T ω hm hj)
  unfold Formal81WeightProof.cost
  calc
    j = ∑ _i ∈ Finset.range j, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.clog_pos (by decide) (by omega))

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

def consumed (B : List Level) (j : ℕ) := ∑ i ∈ Finset.range j, wt (lvl B i).V'

private theorem MassBalance_consumed_cons (L : Level) (B : List Level) (j : ℕ) :
    consumed (L::B) (j+1)=wt L.V'+consumed B j := by
  rw [consumed,Finset.sum_range_succ']; simp [consumed,lvl,List.getD,Nat.add_comm]

private theorem MassBalance_base {P sP : List ParseTree} (L : Level) (B : List Level) (hp : L.P=P) (hr : L.stackP=sP) :
      remaining (lvl (L::B) 0)+consumed (L::B) 0=forestWeight (P.drop 1++sP) := by
    simp [lvl,List.getD,consumed,remaining,Level.Res,forestWeight,leaves_append,hp,hr]

private theorem MassBalance_local_balance (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B := buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j<B.length, remaining (lvl B j)+consumed B j=forestWeight (P.drop 1++sP) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro j hj
    have : j=0 := by simpa [buildFrom] using hj
    subst j; apply MassBalance_base <;> rfl
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have : j=0 := by simpa using hj
      subst j; apply MassBalance_base <;> rfl
    · intro j hj; have : j=0 := by simpa using hj
      subst j; apply MassBalance_base <;> rfl
    · obtain ⟨huv,hg,hr,hz,ho⟩ := pattern_boundary F i w P A h0 h1 hl hs
      intro j hj
      cases j with
      | zero => apply MassBalance_base <;> rfl
      | succ j =>
        have hj' := Nat.lt_of_succ_lt_succ hj
        have hb := ih _ _ _ _ _ _ _ _ _ _ hz ho j hj'
        have hstep:=grouping_weight F i w _ _ _ P A sP huv hg hr
        rw [MassBalance_consumed_cons]
        change remaining _ + (forestWeight (slice P 1 _) + consumed _ j)=_
        rw [Nat.add_comm (forestWeight _) (consumed _ j), ←Nat.add_assoc]
        exact (congrArg (· + _) hb).trans hstep

theorem mass_balance (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤topIndex (build F P T)) :
    remaining (lvl (build F P T) j)+consumed (build F P T) j=P.length := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j<B.length := by change j≤B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hm (S : List ℕ) : forestWeight (S.map fun a => ParseTree.base (.sym a) true)=S.length := by
    induction S with
    | nil => rfl
    | cons y ys ih =>
      change wt ([Leaf.sym y]++leavesOf _) = _
      rw [wt_add]; change 1+forestWeight (_ : List ParseTree)=_
      rw [ih]; simp [Nat.add_comm]
  have h:=MassBalance_local_balance F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj'
  simpa [hm,build] using h

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

structure Core (D : Level) (w : ℕ) (P T : List ParseTree) (A C : List Bool) (sP sT : List ParseTree) : Prop where
  pat : D.P=P
  txt : D.T=T
  pbits : D.AP=A
  tbits : D.AT=C
  pstack : D.stackP=sP
  tstack : D.stackT=sT
  width : D.w=w

private theorem Adjacent_core_first (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) : Core (lvl (buildFrom F fuel i w P A T C RP RT sP sT) 0) w P T A C sP sT := by
  cases fuel with
  | zero => constructor <;> rfl
  | succ f => rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl

structure Adjacent (F : GroupHash) (L D : Level) : Prop where
  distinct : L.u≠L.v
  span : L.g≤L.P.length
  word : slice (labels L.P) 1 L.g=List.replicate L.c L.u++[L.v]
  first : padRho (labels L.P) L.AP L.u L.c L.v L.g=L.g
  rho : L.rhoT=padRho (labels L.T) L.AT L.u L.c L.v
  ppadding : L.hatP=(pad (labels L.P) L.AP L.u L.c L.v (.marker L.i)).1
  tpadding : L.hatT=(pad (labels L.T) L.AT L.u L.c L.v (.marker L.i)).1
  pnodes : L.hatPt=paddedNodes L.P L.AP L.i L.w L.u L.c L.v
  tnodes : L.hatTt=paddedNodes L.T L.AT L.i L.w L.u L.c L.v
  next : let p:=padGroup F L.i L.w L.u L.c L.v L.P L.AP
         let t:=padGroup F L.i L.w L.u L.c L.v L.T L.AT
         Core D (L.w*L.g) p.2.2.2.2.1 t.2.2.2.2.1 p.2.2.2.2.2.1 t.2.2.2.2.2.1
           (p.2.2.2.2.2.2++L.stackP) (t.2.2.2.2.2.2++L.stackT)

private theorem Adjacent_tail_index {L : Level} {B : List Level} {j : ℕ} (hj : j+1<topIndex (L::B)) : j<topIndex B := by
  simp [topIndex] at *; omega

private theorem Adjacent_all_pairs (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j<topIndex B, Adjacent F (lvl B j) (lvl B (j+1)) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · obtain ⟨hne,hg,hr,hz,ho⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero =>
        refine ⟨hne,hg,?_,hr,rfl,rfl,rfl,rfl,rfl,?_⟩
        · let u:=(labels P).getD 1 default
          let c:=runLength (labels P) u
          exact run_word (labels P) u c rfl (show c+2≤(labels P).length by rw [show (labels P).length=P.length by simp [labels]]; exact hg)
        · apply Adjacent_core_first
      | succ j => exact ih _ _ _ _ _ _ _ _ _ _ hz ho j (Adjacent_tail_index hj)

theorem adjacent (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j<topIndex (build F P T)) :
    Adjacent F (lvl (build F P T) j) (lvl (build F P T) (j+1)) :=
  Adjacent_all_pairs F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

private theorem InverseTriggers_marked_count {A : Type*} (S : List A) (u v z : A) (c p : ℕ) (U : List ℕ) :
    ((padLoop S u c v z p U).2).count true=U.length := by
  induction U generalizing p with
  | nil => simp [padLoop,List.count_replicate]
  | cons x xs ih => simp [padLoop,List.count_replicate,List.count_append,ih,Nat.add_comm]

private theorem InverseTriggers_card_marks (bs : List Bool) :
    ((Finset.range bs.length).filter (fun j => bs.getD j false=true)).card=bs.count true := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    simp only [Finset.card_filter,List.length_cons,Finset.sum_range_succ'] at *
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    cases x <;> simp [List.count_cons,Nat.add_comm]

theorem inverse_trigger {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c y : ℕ) (hne : u≠v) (h : (pad S C u c v z).2.getD y false=true) :
    ∃ x∈trigOcc S C u c v, padRho S C u c v (x+c+1)=y := by
  classical
  let r:=padRho S C u c v
  let e (x : ℕ) := r (x+c+1)
  let U:=trigOcc S C u c v
  let bits:=(pad S C u c v z).2
  let M:=(Finset.range bits.length).filter (fun j => bits.getD j false=true)
  have in_range {j : ℕ} (hj : bits.getD j false=true) : j<bits.length := by
    by_contra! hge
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hge] at hj
  have subset : U.toFinset.image e ⊆ M := by
    intro j hj
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hj
    have hh:= (trigger_boundary S C u v z c x hne (List.mem_toFinset.mp hx)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (in_range hh),hh⟩
  have inj : Function.Injective e := fun _ _ hh => by
    have hh':= (rho_strict S C u c v).injective hh
    omega
  have hc : M.card=U.length := by
    rw [show M.card=bits.count true from InverseTriggers_card_marks bits]
    simpa [bits,pad,U,List.count_cons] using InverseTriggers_marked_count S u v z c 0 U
  have hu : U.Nodup := List.nodup_range.filter _
  have eqn : U.toFinset.image e=M := Finset.eq_of_subset_of_card_le subset (by
    rw [Finset.card_image_of_injective _ inj,List.toFinset_card_of_nodup hu,hc])
  have hm : y∈M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (in_range h),h⟩
  rw [←eqn] at hm
  obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hm
  exact ⟨x,List.mem_toFinset.mp hx,he⟩

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

def pforest (L : Level) := paddedNodes L.P L.AP L.i L.w L.u L.c L.v
def tforest (L : Level) := paddedNodes L.T L.AT L.i L.w L.u L.c L.v
def pcut (L : Level) := (pforest L).length/L.g*L.g
def rightPart (L : Level) := slice (pforest L) (pcut L) (pforest L).length
def txtImage (L : Level) := padRho (labels L.T) L.AT L.u L.c L.v

structure ParentFacts (L D : Level) : Prop where
  plen : D.P.length=(pforest L).length/L.g
  tlen : D.T.length=(tforest L).length/L.g
  width : D.w=L.w*L.g
  remainder : D.Res=leavesOf (rightPart L)++L.Res
  text : D.Tbar=leavesOf (tforest L)++leavesOf L.stackT
  bits : D.AT=groupedBits (paddedBits L.T L.AT L.i L.u L.c L.v) ((tforest L).length/L.g) L.g

theorem parent_facts (F : GroupHash) (L D : Level) (h : Adjacent F L D) : ParentFacts L D := by
  let Z:=payload L.P L.AP L.i L.w L.u L.c L.v
  let W:=payload L.T L.AT L.i L.w L.u L.c L.v
  let f:=parentNode F L.i L.u L.v L.c
  obtain ⟨_,hlenZ,hz⟩:=payload_spec L.P L.AP L.i L.w L.u L.c L.v h.distinct
  obtain ⟨_,hlenW,hw⟩:=payload_spec L.T L.AT L.i L.w L.u L.c L.v h.distinct
  change Z.length=(pforest L).length at hlenZ
  change W.length=(tforest L).length at hlenW
  change Z.map Prod.snd=pforest L at hz
  change W.map Prod.snd=tforest L at hw
  obtain ⟨hp,ht,hA,hC,hsp,hst,hwidth⟩:=h.next
  change D.P=chunks f Z L.g at hp
  change D.T=chunks f W L.g at ht
  change D.stackP=tailNodes Z L.g++L.stackP at hsp
  change D.stackT=tailNodes W L.g++L.stackT at hst
  have tail : tailNodes Z L.g=rightPart L := by simp [rightPart,pcut,←hz,tailNodes,slice]
  have cover:=covered_leaves F L.i L.u L.v L.c W
  change leavesOf (chunks f W L.g)++leavesOf (tailNodes W L.g)=leavesOf (W.map Prod.snd) at cover
  rw [hw] at cover
  constructor
  · rw [hp]; simp [chunks,hlenZ]
  · rw [ht]; simp [chunks,hlenW]
  · exact hwidth
  · simp only [Level.Res,hsp,tail,leaves_append]
  · simp only [Level.Tbar,ht,hst,leaves_append,←List.append_assoc,cover]
  · change D.AT=groupedBits _ (W.length/L.g) L.g at hC
    rwa [hlenW] at hC

theorem preimage (F : GroupHash) (L D : Level) (h : Adjacent F L D) (y : ℕ) (hy : y∈D.Ai) :
    ∃ x∈L.UT, L.jump x=y := by
  have facts:=parent_facts F L D h
  obtain ⟨hmax,hact⟩:=hy
  rw [facts.tlen] at hmax
  rw [facts.bits] at hact
  have a : (paddedBits L.T L.AT L.i L.u L.c L.v).getD (y*L.g) false=true := by
    simpa [groupedBits,List.getD_eq_getElem?_getD,show y<(tforest L).length/L.g+1 by omega] using hact
  obtain ⟨x,hx,he⟩:=inverse_trigger (labels L.T) L.AT L.u L.v (.marker L.i) L.c (y*L.g) h.distinct a
  refine ⟨x,hx,?_⟩
  change L.rhoT (x+L.c+1)/L.g=y
  rw [h.rho,he,Nat.mul_div_cancel _ (show 0<L.g by unfold Level.g; omega)]

theorem preimage_coordinate (F : GroupHash) (L D : Level) (h : Adjacent F L D) {x y : ℕ}
    (hx : x∈L.UT) (hy : L.jump x=y) : txtImage L (x+L.c+1)=y*L.g := by
  have hd:=(trigger_boundary (labels L.T) L.AT L.u L.v (.marker L.i) L.c x h.distinct hx).1
  change L.rhoT (x+L.c+1)/L.g=y at hy
  rw [h.rho] at hy
  rw [←hy]; exact (Nat.div_mul_cancel hd).symm

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

theorem greedy_cover (A : Finset ℕ) (m : ℕ) : ∃ Z : List ℕ,
    (∀ z∈Z, z∈A) ∧ Z.Pairwise (fun i j => i+m<j) ∧
    ∀ x∈A, ∃ z∈Z, z≤x ∧ x≤z+m := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · let z:=A.min' h
      let B:=A.filter (fun y => z+m<y)
      have hz : z∈A := Finset.min'_mem A h
      have hb : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, by
        intro eqn
        have hz' : z∈B := eqn ▸ hz
        have := (Finset.mem_filter.mp hz').2
        omega⟩
      obtain ⟨zs,sub,sep,cover⟩:=ih B hb
      refine ⟨z::zs,?_,List.pairwise_cons.mpr ⟨fun x hx => (Finset.mem_filter.mp (sub x hx)).2,sep⟩,?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl|hs
        · exact hz
        · exact (Finset.mem_filter.mp (sub _ hs)).1
      · intro x hx
        by_cases close : x≤z+m
        · exact ⟨z,by simp,Finset.min'_le _ _ hx,close⟩
        obtain ⟨v,hv,hle,hend⟩:=cover x (Finset.mem_filter.mpr ⟨hx,by omega⟩)
        exact ⟨v,List.mem_cons_of_mem _ hv,hle,hend⟩
    · exact ⟨[],by simp,by simp,by simpa [Finset.not_nonempty_iff_eq_empty.mp h]⟩

theorem interval_charge (xs : List ℕ) (left right : ℕ→ℕ) (f : ℕ→ℝ) (τ : ℝ) (N lo : ℕ)
    (hm : Monotone f) (sep : xs.Pairwise (fun x y => right x ≤ left y))
    (hlo : ∀ x∈xs, lo≤left x) (hhi : ∀ x∈xs,right x≤N) (hloN : lo≤N)
    (charge : ∀ x∈xs, τ≤f (right x)-f (left x)) :
    xs.length*τ ≤ f N-f lo := by
  induction xs generalizing lo with
  | nil => simpa using sub_nonneg.mpr (hm hloN)
  | cons x xs ih =>
    obtain ⟨hx,hs⟩:=List.pairwise_cons.mp sep
    have hd:=ih (right x) hs hx (fun t ht => hhi t (.tail _ ht)) (hhi x (.head _))
      (fun t ht => charge t (.tail _ ht))
    have head:=charge x (.head _)
    have start:=hm (hlo x (.head _))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

theorem wt_take_mono (S : List Leaf) : Monotone (fun i => (wt (S.take i):ℝ)) := by
  intro a b hab
  dsimp only
  rw [prefix_split S a b hab,wt_add]
  exact_mod_cast Nat.le_add_right _ _

theorem eligible_cover (L : Level) (τ : ℝ) (hshort : L.Res.length<L.w) :
    ∃ Z : List ℕ, (∀ z∈Z, z∈L.Ai ∩ L.Wi τ) ∧
      (Z.length:ℝ)*τ≤wt L.Tbar ∧
      ∀ x∈L.Ai ∩ L.Wi τ, ∃ z∈Z, z≤x ∧ x≤z+L.mi := by
  classical
  let A:=(Finset.range (L.T.length+1)).filter (fun x => x∈L.Ai ∩ L.Wi τ)
  have mem (x : ℕ) : x∈A ↔ x∈L.Ai ∩ L.Wi τ := by
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1.1),h⟩
  obtain ⟨Z,sub,sep,hcov⟩:=greedy_cover A L.mi
  have hz (z : ℕ) (h : z∈Z) := (mem z).mp (sub z h)
  refine ⟨Z,hz,?_,fun x hx => hcov x ((mem x).mpr hx)⟩
  let f (i : ℕ):= (wt (L.Tbar.take i):ℝ)
  have hl (x : ℕ) : x*L.w≤L.e x := by
    have h:=Nat.mul_le_mul_right L.w (Nat.le_add_right x L.mi)
    unfold Level.e; omega
  have disjoint : Z.Pairwise (fun x y => L.e x≤y*L.w) := sep.imp (by
    intro x y h
    have hh:=Nat.mul_le_mul_right L.w (show x+L.mi+1≤y from h)
    rw [Nat.add_mul,one_mul] at hh; unfold Level.e; omega)
  have h:=interval_charge Z (fun x => x*L.w) L.e f τ L.Tbar.length 0 (wt_take_mono L.Tbar) disjoint
    (fun _ _ => Nat.zero_le _) (fun x hx => (hz x hx).2.2.1) (Nat.zero_le _) (by
      intro x hx
      have hh:=(hz x hx).2.2.2
      dsimp [f]
      rw [prefix_split _ _ _ (hl x),wt_add,Nat.cast_add,add_sub_cancel_left]
      exact hh)
  simpa [f,wt] using h

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

private theorem GridOrigin_count_lt (c d : ℕ) : padCount c d < c+2 := by
  have h:=Int.emod_lt_of_pos (1-(d:ℤ)) (show (0:ℤ)<c+2 by omega)
  unfold padCount; omega

private theorem GridOrigin_increment (c j p : ℕ) (xs : List ℕ) (hs : xs.Pairwise (·<·)) :
    let s:=padShift c j p xs
    let t:=padShift c (j+1) p xs
    t ≤ s+(c+1) ∧ (s<t → ∃ a∈xs, a+c+1=j+1) := by
  dsimp only
  induction xs generalizing p with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hf,ho⟩:=List.pairwise_cons.mp hs
    by_cases h : x+c+1≤j
    · simp only [padShift,if_pos h,if_pos (show x+c+1≤j+1 by omega)]
      obtain ⟨hb,he⟩:=ih (x+c+1) ho
      constructor
      · omega
      · intro ht
        obtain ⟨a,ha,hj⟩:=he (by omega)
        exact ⟨a,List.mem_cons_of_mem x ha,hj⟩
    · by_cases e : x+c+1=j+1
      · have hz : padShift c (j+1) (x+c+1) xs=0 := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hxy := hf y (by simp)
            rw [padShift,if_neg (by omega)]
        simp only [padShift,if_neg h,if_pos e.le,hz,Nat.add_zero,Nat.zero_add]
        exact ⟨by have := GridOrigin_count_lt c (x-p); omega, fun _ => ⟨x,by simp,e⟩⟩
      · simp only [padShift,if_neg h,if_neg (show ¬x+c+1≤j+1 by omega)]; simp

theorem rho_gap {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c k : ℕ) (hne : u≠v) :
    let r:=padRho S C u c v
    r (k+1)≤r k+(c+2) ∧ (r k+1<r (k+1) → c+2∣r (k+1)) := by
  let U:=trigOcc S C u c v
  have hs : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  obtain ⟨hb,he⟩:=GridOrigin_increment c k 0 U hs
  constructor
  · change k+1+padShift c (k+1) 0 U≤(k+padShift c k 0 U)+(c+2)
    omega
  · intro hg
    change k+padShift c k 0 U+1<k+1+padShift c (k+1) 0 U at hg
    obtain ⟨a,ha,he'⟩:=he (by omega)
    have hdiv := (trigger_boundary S C u v z c a hne ha).1
    rwa [he'] at hdiv

/-- Every group starts at the copy of an original symbol. The residual's first node
has the same property, regardless of the final incomplete group size. -/
theorem grid_origin (r : ℕ→ℕ) (g n b : ℕ) (hr : StrictMono r) (hz : r 0=0) (hg : 0<g)
    (hgap : ∀ k, r (k+1)≤r k+g ∧ (r k+1<r (k+1) → g∣r (k+1)))
    (hd : g∣b) (hb : b<r n) : ∃ k<n, r k=b := by
  have hex : ∃ j, b<r j := ⟨n,hb⟩
  let j:=Nat.find hex
  have hj : b<r j := Nat.find_spec hex
  have hjn : j≤n := Nat.find_min' hex hb
  have hjp : j≠0 := by rintro he; rw [he,hz] at hj; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hjp
  have hlo : r k≤b := le_of_not_gt (Nat.find_min hex (show k<j by omega))
  refine ⟨k,by omega,?_⟩
  by_contra! hne
  have hlt : r k<b := by omega
  rw [hk] at hj
  change b<r (k+1) at hj
  obtain ⟨hwidth,hdiv⟩:=hgap k
  obtain ⟨v,hv⟩:=hdiv (by omega)
  obtain ⟨q,hq⟩:=hd
  have hprod : g*q<g*v := by omega
  have hqv : q<v := Nat.lt_of_mul_lt_mul_left hprod
  have hh:=Nat.mul_le_mul_left g (show q+1≤v by omega)
  rw [Nat.mul_succ] at hh
  omega

theorem tree_at_boundary (S : List ParseTree) (C : List Bool) (u v : Label) (c i w b : ℕ)
    (hne : u≠v) (hd : c+2∣b) (hb : b<(paddedNodes S C i w u c v).length) :
    ∃ k<S.length, padRho (labels S) C u c v k=b ∧
      (paddedNodes S C i w u c v).getD b default=S.getD k default := by
  let r:=padRho (labels S) C u c v
  have hz : r 0=0 := by unfold r padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  obtain ⟨k,hk,he⟩:=grid_origin r (c+2) S.length b (rho_strict ..) hz (by omega)
    (fun k => rho_gap (labels S) C u v (.marker i) c k hne) hd (by simpa [paddedNodes,expand,r] using hb)
  refine ⟨k,hk,he,?_⟩
  have ex:=expand_eq S r (.padding i w) (rho_strict ..) hk
  rw [he] at ex
  simpa [paddedNodes,r,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem (show b<(expand S r (.padding i w)).length from hb)] using ex

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

def RawHead (leaves : List Leaf) := ∃ a, leaves.head?=some (.sym a)
def RawNodes (skip : ℕ) (S : List ParseTree) := ∀ j (hj : j<S.length), skip≤j → RawHead S[j].leaves

private theorem RawHeads_head_forest {S : List ParseTree} {h : 0<S.length} (hh : RawHead S[0].leaves) :
    RawHead (leavesOf S) := by
  cases S with
  | nil => simp at h
  | cons t ts =>
    obtain ⟨a,ha⟩:=hh
    refine ⟨a,?_⟩
    change (t.leaves++leavesOf ts).head?=_
    simp [List.head?_append,show t.leaves.head?=some (.sym a) from ha]

private theorem RawHeads_head_slice (S : List ParseTree) {b e : ℕ} (hb : b<S.length) (he : b<e)
    (h : RawHead S[b].leaves) : RawHead (leavesOf (slice S b e)) := by
  have hpos : 0<(slice S b e).length := by simp [slice]; omega
  apply RawHeads_head_forest (h:=hpos)
  simpa only [slice,List.getElem_take,List.getElem_drop,Nat.add_zero] using h

private theorem RawHeads_good_grid (S : List ParseTree) (C : List Bool) (u v : Label) (c i w skip j : ℕ)
    (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) (hb : skip≤j)
    (hj : j*(c+2)<(paddedNodes S C i w u c v).length) :
    RawHead ((paddedNodes S C i w u c v)[j*(c+2)]).leaves := by
  obtain ⟨k,hk,he,ht⟩:=tree_at_boundary S C u v c i w (j*(c+2)) hne (dvd_mul_left ..) hj
  have hsame : (paddedNodes S C i w u c v)[j*(c+2)]=S[k] := by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using ht
  rw [hsame]
  apply hs k hk
  by_contra! hlt
  have hzero : k=0 := by omega
  subst k
  have h0 : padRho (labels S) C u c v 0=0 := by
    unfold padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  rw [h0] at he
  have hjp : 0<j := by omega
  have hz:=Nat.mul_pos hjp (show 0<c+2 by omega)
  omega

theorem raw_group (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w skip : ℕ) (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) :
    let G:=padGroup F i w u c v S C
    RawNodes skip G.2.2.2.2.1 ∧
      (skip≤G.2.2.2.2.1.length → G.2.2.2.2.2.2≠[] → RawHead (leavesOf G.2.2.2.2.2.2)) := by
  let g:=c+2
  let H:=paddedNodes S C i w u c v
  let Z:=payload S C i w u c v
  let f:=parentNode F i u v c
  let q:=Z.length/g
  have hg : 0<g := by dsimp [g]; omega
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  have hlen : Z.length=H.length := (payload_spec S C i w u c v hne).2.1
  have maps (a b : ℕ) : (slice Z a b).map Prod.snd=slice H a b := by simp [←hz,slice]
  constructor
  · intro j hj hsj
    change j<(chunks f Z g).length at hj
    have hjq : j<q := by simpa [chunks,q] using hj
    have hbound := (Nat.mul_le_mul_right g (show j+1≤q by omega)).trans (Nat.div_mul_le_self Z.length g)
    have hjh : j*g<H.length := by rw [Nat.add_mul,one_mul] at hbound; omega
    have hhead:=RawHeads_good_grid S C u v c i w skip j hne hs hskip hsj hjh
    have hcur:=RawHeads_head_slice H hjh (show j*g<(j+1)*g by rw [Nat.add_mul,one_mul]; omega) hhead
    change RawHead ((chunks f Z g)[j]).leaves
    simpa [chunks,f,parent_leaves,maps] using hcur
  · intro hsq hR
    change skip≤(chunks f Z g).length at hsq
    have hskipq : skip≤q := by simpa [chunks,q] using hsq
    change (slice Z (q*g) Z.length).map Prod.snd≠[] at hR
    have hbound : q*g<Z.length := by
      by_contra! bad
      simp [slice,List.drop_eq_nil_of_le bad] at hR
    have hjh : q*g<H.length := hbound.trans_eq hlen
    have hhead := RawHeads_good_grid S C u v c i w skip q hne hs hskip hskipq hjh
    change RawHead (leavesOf ((slice Z (q*g) Z.length).map Prod.snd))
    rw [maps]
    exact RawHeads_head_slice H hjh hbound hhead

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

structure HeadInvariant (L : Level) : Prop where
  pat : RawNodes 1 L.P
  txt : RawNodes 0 L.T
  residual : L.Res ≠ [] → RawHead L.Res

private theorem ReachableHeads_all_heads (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hp : RawNodes 1 P) (ht : RawNodes 0 T) (hs : leavesOf sP≠[] → RawHead (leavesOf sP)) :
    ∀ L∈buildFrom F fuel i w P A T C RP RT sP sT, HeadInvariant L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hstop
    · intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
    · intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
    · intro L h
      rcases List.mem_cons.mp h with rfl|hnext
      · exact ⟨hp,ht,hs⟩
      · let u:=(labels P).getD 1 default
        let c:=runLength (labels P) u
        let v:=(labels P).getD (c+1) default
        let G:=padGroup F i w u c v P A
        let R:=G.2.2.2.2.2.2
        obtain ⟨hne,hg,hstart,hzero,hone⟩:=pattern_boundary F i w P A h0 h1 hl hstop
        obtain ⟨hpa,hra⟩:=raw_group F P A u v c i w 1 hne hp le_rfl
        have hta := (raw_group F T C u v c i w 0 hne ht (by decide)).1
        have hq : 1≤G.2.2.2.2.1.length := by
          let Z:=payload P A i w u c v
          change 1≤(chunks (parentNode F i u v c) Z (c+2)).length
          simp only [chunks,List.length_map,List.length_range]
          have hlen : Z.length=padRho (labels P) A u c v P.length := by
            simpa [Z,paddedNodes,expand] using (payload_spec P A i w u c v hne).2.1
          have hval := (rho_strict (labels P) A u c v).monotone hg
          change padRho (labels P) A u c v (c+2)=c+2 at hstart
          rw [hstart,←hlen] at hval
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hval)
        have htail : leavesOf (R++sP)≠[] → RawHead (leavesOf (R++sP)) := by
          rw [leaves_append]
          by_cases hnil : R=[]
          · simpa [hnil,leavesOf] using hs
          · obtain ⟨a,ha⟩:=hra hq hnil
            exact fun _ => ⟨a,by simp only [List.head?_append]; change ((leavesOf R).head?.or _)=_; rw [ha]; rfl⟩
        exact ih _ _ _ _ _ _ _ _ _ _ hzero hone hpa hta htail L hnext

theorem reachable_heads (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤topIndex (build F P T)) :
    HeadInvariant (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j<B.length := by change j≤B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j∈B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  apply ReachableHeads_all_heads F _ _ _ _ _ _ _ _ _ _ _ rfl (by simp [List.getD]) _ _ _ _ hmem
  · intro z hz hpos
    cases z with
    | zero => omega
    | succ z => exact ⟨P[z]'(by simpa using hz), by simp [ParseTree.leaves]⟩
  · intro z hz _; exact ⟨T[z]'(by simpa using hz),by simp [ParseTree.leaves]⟩
  · simp [leavesOf]

theorem residual_head (F : GroupHash) (P T : List ℕ) (_hm : 1≤P.length) (_hmn : P.length≤T.length)
    (_hn : T.length≤2*P.length) :
    let B:=build F P T
    ∀ i≤topIndex B, (lvl B i).Res≠[] → ∃ a, (lvl B i).Res.head?=some (.sym a) := by
  dsimp only
  intro i hi
  exact (reachable_heads F P T i hi).residual

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

theorem erase_group (F : GroupHash) (S RP : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) :
    let G:=padGroup F i w u c v S C
    erase (leavesOf (G.2.2.2.2.1 ++ (G.2.2.2.2.2.2++RP))) .hash=erase (leavesOf (S++RP)) .hash := by
  let Z:=payload S C i w u c v
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  have he:=erased_prefix S r (rho_strict ..) h0 i w S.length le_rfl
  have hh : (expand S r (.padding i w)).length=r S.length := by simp [expand]
  rw [←hh,List.take_length,List.take_length] at he
  have hc:=covered_leaves F i u v c Z
  rw [hz] at hc
  dsimp only
  rw [leaves_append,leaves_append,←List.append_assoc]
  change erase ((leavesOf (chunks _ Z _)++leavesOf (tailNodes Z _))++leavesOf RP) .hash=_
  change leavesOf (chunks (parentNode F i u v c) Z (c+2))++leavesOf (tailNodes Z (c+2))=leavesOf H at hc
  rw [hc,leaves_append]
  change erase ((leavesOf (expand S r (.padding i w)))++leavesOf RP) .hash=_
  simpa only [erase,List.filter_append] using congrArg (· ++ erase (leavesOf RP) .hash) he

private theorem FirstAndErasure_fixed_before (r : ℕ→ℕ) (hr : StrictMono r) {k g : ℕ} (hf : r g=g) (hk : k≤g) :
    r k=k := by
  have h:=hr.add_le_nat (g-k) k
  rw [Nat.sub_add_cancel hk,hf] at h
  have hlow : k≤r k := hr.le_apply
  omega

theorem first_payload (F : GroupHash) (S : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) (hg : c+2≤S.length) (hf : padRho (labels S) C u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S C
    G.2.2.2.2.1.head?.map ParseTree.leaves=some (leavesOf (S.take (c+2))) := by
  let g:=c+2
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let r:=padRho (labels S) C u c v
  change g≤S.length at hg
  have hr : StrictMono r := rho_strict ..
  have hH : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  change r g=g at hf
  have hmax := hr.monotone hg
  rw [hf,←hH] at hmax
  have hzg : g≤Z.length := by simpa [←hz] using hmax
  have qpos : 0<Z.length/g := (Nat.le_div_iff_mul_le (show 0<g by dsimp [g]; omega)).mpr (by simpa using hzg)
  have inherit : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hmax,Nat.min_eq_left hg])
    intro k hk _
    have hkg : k<g := (List.length_take_le ..).trans_lt' hk
    have hks : k<S.length := hkg.trans_le hg
    have hkh : k<H.length := hkg.trans_le hmax
    have e:=expand_eq S r (.padding i w) hr hks
    rw [FirstAndErasure_fixed_before r hr hf hkg.le] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hks,List.getElem?_eq_getElem hkh] using e
  have hmap : (Z.take g).map Prod.snd=S.take g := by rw [List.map_take,hz,inherit]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.leaves)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using qpos),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero,parent_leaves,hmap]
  rfl

def priorTriggers (B : List Level) (j : ℕ) := (List.range j).flatMap (fun k => (lvl B k).V')

private theorem FirstAndErasure_prior_cons (L : Level) (B : List Level) (j : ℕ) :
    priorTriggers (L::B) (j+1)=L.V'++priorTriggers B j := by
  simp [priorTriggers,List.range_succ_eq_map,List.flatMap_map,Function.comp_def,lvl,List.getD]

structure History (B : List Level) (j : ℕ) (guard Praw Traw : List Leaf) : Prop where
  head : (lvl B j).P.head?.map ParseTree.leaves=some (guard++priorTriggers B j)
  p : erase (lvl B j).Pbar .hash=Praw
  t : erase (lvl B j).Tbar .hash=Traw
  act : (lvl B j).AP.getD 1 false=true

private theorem FirstAndErasure_now {S V RP RT : List ParseTree} {A : List Bool} (L : Level) (B : List Level)
    (hp : L.P=S) (ht : L.T=V) (ha : L.AP=A) (hrp : L.stackP=RP) (hrt : L.stackT=RT)
    {guard : List Leaf} (hguard : S.head?.map ParseTree.leaves=some guard) (hactive : A.getD 1 false=true) :
    History (L::B) 0 guard (erase (leavesOf (S++RP)) .hash) (erase (leavesOf (V++RT)) .hash) := by
  constructor
  · simpa [priorTriggers,lvl,List.getD,hp] using hguard
  · change erase (leavesOf (L.P++L.stackP)) .hash=_; rw [hp,hrp]
  · change erase (leavesOf (L.T++L.stackT)) .hash=_; rw [ht,hrt]
  · exact ha ▸ hactive

private theorem FirstAndErasure_all_history (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (guard : List Leaf) (hguard : P.head?.map ParseTree.leaves=some guard)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j<B.length, History B j guard (erase (leavesOf (P++sP)) .hash) (erase (leavesOf (T++sT)) .hash) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT guard with
  | zero =>
    intro j hj; have : j=0 := by simpa [buildFrom] using hj
    subst j; exact FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have : j=0 := by simpa using hj
      subst j; exact FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
    · intro j hj; have : j=0 := by simpa using hj
      subst j; exact FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
    · obtain ⟨hne,hg,hfirst,hzero,hone⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero => exact FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
      | succ j =>
        let u:=(labels P).getD 1 default
        let c:=runLength (labels P) u
        let v:=(labels P).getD (c+1) default
        let g:=c+2
        have e:=first_payload F P A i w c u v hne hg hfirst
        have head : leavesOf (P.take g)=guard++leavesOf (slice P 1 g) := by
          rw [prefix_split P 1 g (by dsimp [g]; omega),leaves_append]
          congr 1
          cases P with
          | nil => simp at hguard
          | cons p ps => simpa [leavesOf] using hguard
        rw [head] at e
        obtain ⟨hb,hp,ht,ha⟩:=ih _ _ _ _ _ _ _ _ _ _ _ e hzero hone j (Nat.lt_of_succ_lt_succ hj)
        refine ⟨?_,?_,?_,ha⟩
        · rw [FirstAndErasure_prior_cons,←List.append_assoc]; exact hb
        · exact hp.trans (erase_group F P sP A i w c u v hne)
        · exact ht.trans (erase_group F T sT C i w c u v hne)

theorem hierarchy_structure (F : GroupHash) (P T : List ℕ) (_hm : 1≤P.length)
    (_hmn : P.length≤T.length) (_hn : T.length≤2*P.length) :
    let B := build F P T
    ∀ i≤topIndex B,
      let L := lvl B i
      L.P.head?.map ParseTree.leaves = some (Leaf.guard :: (List.range i).flatMap fun j => (lvl B j).V') ∧
        (erase L.Pbar Leaf.hash = (lvl B 0).Pbar ∧ erase L.Tbar Leaf.hash = (lvl B 0).Tbar) ∧
        (1<L.P.length → L.AP.getD 1 false=true) ∧
        ((∀ t∈L.P.drop 1, ∃ a, t.leaves.head?=some (Leaf.sym a)) ∧
          ∀ t∈L.T, ∃ a, t.leaves.head?=some (Leaf.sym a)) ∧
        (leavesOf L.stackP).length<L.w ∧ (leavesOf L.stackT).length<L.w := by
  dsimp only
  intro j hj
  let B:=build F P T
  let L:=lvl B j
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j<B.length := by change j≤B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have baseTxt (S : List ℕ) : leavesOf (S.map (fun a => ParseTree.base (.sym a) true))=S.map Leaf.sym := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,ParseTree.leaves] using ih
  have clear (S : List ℕ) : erase (S.map Leaf.sym) .hash=S.map Leaf.sym := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [erase] using ih
  have hbase : (lvl B 0).Pbar=Leaf.guard :: P.map Leaf.sym ∧ (lvl B 0).Tbar=T.map Leaf.sym := by
    unfold B build; rw [buildFrom]; dsimp only
    split_ifs <;> constructor <;>
      change leavesOf (_++[])=_ <;> simp only [List.append_nil] <;>
      first | apply baseTxt | exact congrArg (Leaf.guard :: ·) (baseTxt P)
  have hs:=FirstAndErasure_all_history F (P.length+2) 0 1 _ _ _ _ [] [] [] [] [Leaf.guard] rfl rfl (by simp [List.getD]) j hj'
  obtain ⟨hp,hpe,hte,ha⟩:=hs
  obtain ⟨headsP,headsT,_⟩:=reachable_heads F P T j hj
  obtain ⟨widthP,widthT⟩:=reachable_shape F P T j hj
  refine ⟨hp,⟨?_,?_⟩,(fun _ => ha),⟨?_,?_⟩,widthP.remainder,widthT.remainder⟩
  · refine hpe.trans (Eq.trans ?_ hbase.1.symm)
    simp only [List.append_nil]
    change erase (Leaf.guard::leavesOf (P.map (fun a => ParseTree.base (.sym a) true))) .hash=Leaf.guard :: P.map Leaf.sym
    rw [baseTxt]; simp [erase,show (P.map Leaf.sym).filter (·≠Leaf.hash)=P.map Leaf.sym from clear P]
  · refine hte.trans (Eq.trans ?_ hbase.2.symm)
    simp only [List.append_nil,baseTxt,clear]
  · intro t ht
    obtain ⟨k,hk,eqn⟩:=List.getElem_of_mem ht
    simp only [List.getElem_drop] at eqn
    exact eqn ▸ headsP (1+k) (by simp only [List.length_drop] at hk; omega) (by omega)
  · intro t ht
    obtain ⟨k,hk,eqn⟩:=List.getElem_of_mem ht
    exact eqn ▸ headsT k hk (Nat.zero_le _)

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

noncomputable def activeFin (L : Level) : Finset ℕ :=
  (Finset.range (L.T.length+1)).filter (fun x => L.AT.getD x false=true)

theorem active_mem (L : Level) (x : ℕ) : x∈activeFin L ↔ x∈L.Ai := by
  simp only [activeFin,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]; rfl

theorem active_card_step (F : GroupHash) (L D : Level) (h : Adjacent F L D) :
    (activeFin D).card≤L.UT.toFinset.card ∧ L.UT.toFinset.card≤(activeFin L).card := by
  have hsub : activeFin D⊆L.UT.toFinset.image L.jump := by
    intro y hy; obtain ⟨x,hx,he⟩:=preimage F L D h y ((active_mem D y).mp hy)
    exact Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,he⟩
  refine ⟨(Finset.card_le_card hsub).trans Finset.card_image_le,Finset.card_le_card ?_⟩
  intro x hx
  obtain ⟨hr,hit⟩:=List.mem_filter.mp (List.mem_toFinset.mp hx)
  have hx':=List.mem_range.mp hr
  change x<(labels L.T).length-L.c at hx'
  simp only [labels,List.length_map] at hx'
  exact (active_mem L x).mpr ⟨by omega,(of_decide_eq_true hit).2⟩

theorem raw_text_weight (F : GroupHash) (P T : List ℕ) (hm : 1≤P.length) (hmn : P.length≤T.length)
    (hn : T.length≤2*P.length) (j : ℕ) (hj : j≤topIndex (build F P T)) :
    wt (lvl (build F P T) j).Tbar=T.length := by
  let B:=build F P T
  obtain ⟨_,⟨_,ht⟩,_,_,_,_⟩:=hierarchy_structure F P T hm hmn hn j hj
  have eqw (s : List Leaf) : wt (erase s .hash)=wt s := by
    induction s with
    | nil => rfl
    | cons a xs ih => cases a <;> simpa [erase,wt] using ih
  have h:=congrArg wt ht
  rw [eqw] at h
  apply h.trans
  have raw (S : List ℕ) : wt (leavesOf (S.map fun a => ParseTree.base (.sym a) true))=S.length := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,wt,ParseTree.leaves] using ih
  unfold build; rw [buildFrom]; dsimp only
  split_ifs <;> change wt (leavesOf (List.map _ T++[]))=_ <;> rw [List.append_nil] <;> exact raw T

theorem trigger_charge {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (j : ℕ)
    (hm : 1≤P.length) (hmn : P.length≤T.length) (hn : T.length≤2*P.length)
    (hj : j<topIndex (seededBuild P T ω)) (τ : ℝ) (heavy : (lvl (seededBuild P T ω) j).IsHeavy τ) :
    let L:=lvl (seededBuild P T ω) j
    (L.UT.length:ℝ)*τ≤T.length := by
  let B:=seededBuild P T ω
  let L:=lvl B j
  let w:=L.w
  let f (k : ℕ):=(wt (L.Tbar.take k):ℝ)
  have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) j hj
  have shape := (reachable_shape (seededF ω) (rawStr P) (rawStr T) j hj.le).2
  have hend (x : ℕ) (hx : x∈L.UT) : x+L.c+1≤L.T.length := by
    have h:= List.mem_range.mp (List.mem_filter.mp hx).1
    change x<(labels L.T).length-L.c at h
    simp only [labels,List.length_map] at h; omega
  have tbar : L.Tbar=leavesOf L.T++leavesOf L.stackT := leaves_append ..
  have lim : L.T.length*w≤L.Tbar.length := by
    have h : (leavesOf L.T).length=L.T.length*w := flat_length _ _ w shape.width
    rw [tbar,List.length_append,h]; omega
  have charge (x : ℕ) (hx : x∈L.UT) : τ≤f ((x+L.c+1)*w)-f (x*w) := by
    let a:=x+L.c+1
    let U:=slice L.P 1 L.g
    let V:=slice L.T x a
    have eqn:= (of_decide_eq_true (List.mem_filter.mp hx).2).1
    have eqs : labels U=labels V := by
      have h:=adj.word.trans eqn.symm
      simpa [labels,slice,U,V,a,L,B,seededBuild] using h
    have hh:= weight_lists U V eqs (by
      intro p hp t ht eqn
      have h:=(Formal81WeightProof.comparable P T hm hmn hn ω j hj.le p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
        t (List.mem_of_mem_drop (List.mem_of_mem_take ht)) eqn).1
      exact_mod_cast (show (wt p.leaves:ℝ)≤2*(wt t.leaves:ℝ) by linarith))
    have cut : slice L.Tbar (x*w) (a*w)=leavesOf V := by
      have h:=prepend_residual L.T (leavesOf L.stackT) w x a 0 (by dsimp [a]; omega) (hend x hx) shape.width
      simpa only [Nat.add_zero,List.take_zero,List.append_nil,V,tbar] using h
    change 2*τ≤(wt (leavesOf U):ℝ) at heavy
    have cast : (wt (leavesOf U):ℝ)≤2*(wt (leavesOf V):ℝ) := by exact_mod_cast hh
    change τ≤(wt (L.Tbar.take (a*w)):ℝ)-wt (L.Tbar.take (x*w))
    rw [prefix_split _ (x*w) (a*w) (Nat.mul_le_mul_right _ (by dsimp [a]; omega)),wt_add,cut,Nat.cast_add,add_sub_cancel_left]
    linarith
  have sep : L.UT.Pairwise (fun a b => (a+L.c+1)*w≤b*w) := by
    have ord : L.UT.Pairwise (·<·) := List.pairwise_lt_range.filter _
    exact ord.imp_of_mem (fun ha hb hlt => Nat.mul_le_mul_right _ (Formal81ResidualProof.trigger_separation adj.distinct ha hb hlt))
  have h:=interval_charge L.UT (fun x => x*w) (fun x => (x+L.c+1)*w) f τ L.Tbar.length 0
    (wt_take_mono _) sep (fun _ _ => Nat.zero_le _) (fun x hx => (Nat.mul_le_mul_right w (hend x hx)).trans lim)
    (Nat.zero_le _) charge
  have total:=raw_text_weight (seededF ω) (rawStr P) (rawStr T) (by simpa [rawStr] using hm)
    (by simpa [rawStr] using hmn) (by simpa [rawStr] using hn) j hj.le
  have ht : wt L.Tbar=T.length := by simpa [rawStr,L,B,seededBuild] using total
  simpa only [f,List.take_length,List.take_zero,show wt []=0 by rfl,Nat.cast_zero,sub_zero,ht] using h

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

theorem level_cover {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤P.length) (hmn : P.length≤T.length) (hn : T.length≤2*P.length)
    (r : ℕ) (hr : r≤topIndex (seededBuild P T ω)) :
    let B:=seededBuild P T ω
    let τ:=(P.length:ℝ)/(4*bigL σ P.length)
    let L:=lvl B r
    ∃ Z : List ℕ, Z.length≤8*bigL σ P.length ∧ ∀ x,
      x∈L.Ai ∩ L.Wi τ ∨ ((∃ j<r, (lvl B j).IsHeavy τ) ∧ x∈L.Ai) →
      ∃ z∈Z,z≤x ∧ x≤z+L.mi := by
  classical
  let B:=seededBuild P T ω
  let L:=lvl B r
  let τ:=(P.length:ℝ)/(4*bigL σ P.length)
  change r≤topIndex B at hr
  have hs : 0<σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hlog:=Nat.clog_pos (b:=2) (n:=P.length+σ) (by decide) (by omega)
  have hl : (0:ℝ)<bigL σ P.length := by unfold bigL; positivity
  have bound (a : ℕ) (ha : (a:ℝ)*τ≤T.length) : a≤8*bigL σ P.length := by
    have hd : (0:ℝ)<4*bigL σ P.length := by positivity
    have h1 : (a:ℝ)*P.length≤T.length*(4*bigL σ P.length) := by
      apply (div_le_iff₀ hd).mp
      simpa only [τ,mul_div_assoc] using ha
    have h2 : (T.length:ℝ)≤2*P.length := by exact_mod_cast hn
    have h3:=mul_le_mul_of_nonneg_right h2 hd.le
    have hp : (0:ℝ)<P.length := by exact_mod_cast hm
    have h4 : (a:ℝ)≤8*bigL σ P.length := by nlinarith [h1.trans h3]
    exact_mod_cast h4
  change ∃ Z : List ℕ, _ ∧ ∀ x, x∈L.Ai ∩ L.Wi τ ∨ ((∃ j<r, (lvl B j).IsHeavy τ) ∧ x∈L.Ai) → _
  by_cases hist : ∃ j<r, (lvl B j).IsHeavy τ
  · obtain ⟨j,hj,hheavy⟩:=hist
    have card (t : ℕ) (ht : j<t) (hu : t≤r) : (activeFin (lvl B t)).card≤(lvl B j).UT.length := by
      induction t with
      | zero => omega
      | succ t ih =>
        have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) t (show t<topIndex B by omega)
        have step:=active_card_step _ _ _ adj
        by_cases eqn : t=j
        · subst t; exact step.1.trans (List.toFinset_card_le _)
        · exact step.1.trans (step.2.trans (ih (by omega) (by omega)))
    have cnt:=card r hj le_rfl
    have charge:=trigger_charge P T ω j hm hmn hn (hj.trans_le hr) τ hheavy
    refine ⟨(activeFin L).toList,?_,?_⟩
    · simpa only [Finset.length_toList] using cnt.trans (bound _ charge)
    · intro x hx
      have hx' : x∈L.Ai := hx.elim (fun h => h.1) (fun h => h.2)
      exact ⟨x,Finset.mem_toList.mpr ((active_mem L x).mpr hx'),le_rfl,Nat.le_add_right _ _⟩
  · have shape:=reachable_shape (seededF ω) (rawStr P) (rawStr T) r hr
    obtain ⟨Z,_,hz,hcov⟩:=eligible_cover L τ shape.1.remainder
    have ht:=raw_text_weight (seededF ω) (rawStr P) (rawStr T) (by simpa [rawStr] using hm)
      (by simpa [rawStr] using hmn) (by simpa [rawStr] using hn) r hr
    have ht' : wt L.Tbar=T.length := by simpa [L,B,seededBuild,rawStr] using ht
    rw [ht'] at hz
    exact ⟨Z,bound _ hz,fun x hx => hcov x (hx.elim id (fun h => False.elim (hist h.1)))⟩

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81HashProof
open ExactPatternStream

def bitStep (a : ℕ) (b : Bool) := 2*a + (if b then 1 else 0)

theorem bit_fold (s : List Bool) (a : ℕ) :
    s.foldl bitStep a=a*2^s.length+bitsVal s := by
  induction s generalizing a with
  | nil => simp [bitsVal]
  | cons x xs ih =>
    change xs.foldl bitStep (bitStep a x) =
      a*2^(xs.length+1) + xs.foldl bitStep (bitStep 0 x)
    rw [ih,ih,pow_succ]
    cases x <;> simp [bitStep] <;> ring

theorem bits_cons (x : Bool) (s : List Bool) :
    bitsVal (x::s)=(if x then 1 else 0)*2^s.length+bitsVal s := by
  change s.foldl bitStep (bitStep 0 x)=_
  rw [bit_fold]
  simp [bitStep]

theorem bits_bound (x : List Bool) : bitsVal x<2^x.length := by
  induction x with
  | nil => decide
  | cons b s ih =>
    rw [bits_cons,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

theorem bits_injective {x y : List Bool} (hl : x.length=y.length) (hv : bitsVal x=bitsVal y) : x=y := by
  induction x generalizing y with
  | nil => simpa using hl.symm
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hl
      rw [bits_cons,bits_cons,hl] at hv
      have hx := bits_bound x
      have hy := bits_bound y
      rw [hl] at hx
      cases a <;> cases b <;> simp only [Bool.false_eq_true,if_false,zero_mul,zero_add,
        ↓reduceIte,one_mul] at hv <;> first | omega | congr 1; apply ih hl; omega

theorem natBits_injective {q x y : ℕ} (hx : x<2^q) (hy : y<2^q)
    (he : natBits q x=natBits q y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<q
  · exact List.map_inj_left.mp he j (by simpa using hj)
  · have hp := Nat.pow_le_pow_right (n:=2) (by decide) (show q ≤ j by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hp),Nat.testBit_lt_two_pow (hy.trans_le hp)]

theorem prime_interval (b : ℕ) (hb : 4 ≤ b) :
    2^(hashQ b-1) ≤ hashPrime b ∧ hashPrime b  ≤ 2^hashQ b := by
  have hq : 1 ≤ hashQ b := by dsimp [hashQ]; omega
  have h := Nat.find_spec (Nat.exists_infinite_primes (2^(hashQ b-1)))
  obtain ⟨r,hr,hr1,hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(hashQ b-1)) (by positivity)
  refine ⟨h.1,?_⟩
  calc
    hashPrime b  ≤  r := Nat.find_min' _ ⟨hr1.le,hr⟩
    _  ≤  2*2^(hashQ b-1) := hr2
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hq]

def block (x : List Bool) (w r : ℕ) :=
  slice (x++List.replicate w false) (r*w) ((r+1)*w)

private theorem HashCodes_block_len (x : List Bool) {r w : ℕ} (hr : r*w  ≤  x.length) :
    (block x w r).length=w := by
  simp [block,slice,Nat.add_mul]
  omega

theorem blocks_cover {L b i : ℕ} (hb : 4 ≤ b) (hi : i<L) :
    i/(hashQ b-1)<hashBlocks L b := by
  let w := hashQ b-1
  have hw : 0<w := by dsimp [w,hashQ]; omega
  change i/w < (L+w-1)/w
  apply (Nat.le_div_iff_mul_le hw).mpr
  rw [Nat.succ_mul]
  have h := Nat.div_mul_le_self i w
  omega

theorem phi_inj {L b : ℕ} (hb : 4 ≤ b) {x y : List Bool} (hx : x.length=L) (hy : y.length=L)
    (he : hashPhi L b x=hashPhi L b y) : x=y := by
  let w := hashQ b-1
  have hw : 0<w := by dsimp [w,hashQ]; omega
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hj
  let r := i/w
  let t := i%w
  have hr : r<hashBlocks L b := blocks_cover hb (hi.trans_eq hx)
  have ht : t<w := Nat.mod_lt _ hw
  have hd : r*w ≤ i := Nat.div_mul_le_self i w
  have hpos : r*w+t=i := by dsimp [r,t]; exact Nat.div_add_mod' i w
  have hxl : (block x w r).length=w := HashCodes_block_len x (by omega)
  have hyl : (block y w r).length=w := HashCodes_block_len y (by omega)
  have hs := List.map_inj_left.mp he r (List.mem_range.mpr hr)
  change ((bitsVal (block x w r):ℕ):ZMod (hashPrime b)) = ((bitsVal (block y w r):ℕ):ZMod (hashPrime b)) at hs
  have hbase : 2^w ≤ hashPrime b := (prime_interval b hb).1
  have hxx : bitsVal (block x w r)<hashPrime b := (bits_bound _).trans_le (by rwa [hxl])
  have hyy : bitsVal (block y w r)<hashPrime b := (bits_bound _).trans_le (by rwa [hyl])
  have hval := congrArg ZMod.val hs
  simp only [ZMod.val_natCast_of_lt hxx,ZMod.val_natCast_of_lt hyy] at hval
  have hblock := bits_injective (hxl.trans hyl.symm) hval
  have hget := List.getElem_of_eq hblock (ht.trans_eq hxl.symm)
  simp only [block,slice,List.getElem_take,List.getElem_drop,hpos,List.getElem_append_left hi,
    List.getElem_append_left hj] at hget
  exact hget

theorem psi_inj {b : ℕ} (hb : 4 ≤ b) (x y : List (ZMod (hashPrime b))) (hx : x.length=2) (hy : y.length=2)
    (he : hashPsi b x=hashPsi b y) : x=y := by
  have hxy : x.flatMap (fun a => natBits (hashQ b) a.val)=y.flatMap (fun a => natBits (hashQ b) a.val) :=
    List.append_cancel_right he
  obtain ⟨a,c,rfl⟩ := List.length_eq_two.mp hx
  obtain ⟨d,e,rfl⟩ := List.length_eq_two.mp hy
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hxy
  have leng (z : ZMod (hashPrime b)) : (natBits (hashQ b) z.val).length=hashQ b := by simp [natBits]
  have first := congrArg (List.take (hashQ b)) hxy
  rw [List.take_left' (leng a),List.take_left' (leng d)] at first
  have inj {u v : ZMod (hashPrime b)} (h : natBits (hashQ b) u.val=natBits (hashQ b) v.val) : u=v :=
    ZMod.val_injective _ (natBits_injective ((ZMod.val_lt _).trans_le (prime_interval b hb).2)
      ((ZMod.val_lt _).trans_le (prime_interval b hb).2) h)
  have had := inj first
  subst d
  have hce := inj (List.append_cancel_left hxy)
  subst e
  rfl

end ExactPatternStream.Formal81HashProof

namespace ExactPatternStream.Formal81HashProof
open ExactPatternStream

theorem at_least_three_blocks {L b : ℕ} (hL : b<L) (hb : 4≤b) : 3≤hashBlocks L b := by
  let w:=hashQ b-1
  have hw : 0<w := by dsimp [w,hashQ]; omega
  change 3≤(L+w-1)/w
  apply (Nat.le_div_iff_mul_le hw).mpr
  dsimp [w,hashQ]; omega

private theorem HashDimensions_reduced_len {F : Type*} [Field F] (a b : F) (x : List F) :
    (mabD a b x).length=dNext x.length := by
  match x with
  | [] | [_] | [_,_] => norm_num [mabD,dNext]
  | _::_::_::xs => simp only [mabD,List.length_cons,HashDimensions_reduced_len a b xs,dNext]; omega

theorem rounds_reach (d : ℕ) (hd : 2≤d) : dNext^[roundsD d] d=2 := by
  have existsRound (n : ℕ) (hn : 2≤n) : ∃ t, dNext^[t] n=2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n=2
      · exact ⟨0,he⟩
      obtain ⟨t,ht⟩:=ih (dNext n) (by dsimp [dNext]; omega) (by dsimp [dNext]; omega)
      exact ⟨t+1, by rw [Function.iterate_succ_apply,ht]⟩
  exact Nat.sInf_mem (existsRound d hd)

theorem rounds_len {F : Type*} [Field F] (s : List (F×F)) (x : List F) :
    (applyRounds s x).length=dNext^[s.length] x.length := by
  induction s generalizing x with
  | nil => rfl
  | cons p s ih =>
    change (applyRounds s (mabD p.1 p.2 x)).length=_
    rw [ih,HashDimensions_reduced_len,List.length_cons,Function.iterate_succ_apply]

theorem hash_width (L b : ℕ) (s : HSeed L b) (x : List Bool) (hx : x.length=L) :
    (hashEval L b s x).length=b := by
  classical
  unfold hashEval
  split_ifs with hab small
  · simp [hx]; omega
  · simp
  · have hd:=at_least_three_blocks (Nat.lt_of_not_ge hab) (show 4≤b by omega)
    have hw : (applyRounds (List.ofFn s) (hashPhi L b x)).length=2 := by
      rw [rounds_len,List.length_ofFn]
      simpa [hashRounds,hab,small,hashPhi] using rounds_reach (hashBlocks L b) (by omega)
    obtain ⟨a,c,he⟩:=List.length_eq_two.mp hw
    rw [he]; simp [hashPsi,natBits,hashQ]; omega

theorem occ_faithful {A B : Type*} [DecidableEq A] [DecidableEq B] (f : A→B) (P T : List A)
    (inj : ∀ x∈T, ∀ y∈P, f x=f y → x=y) : occ (P.map f) (T.map f)=occ P T := by
  ext k
  have mp : slice (T.map f) k (k+P.length)=(slice T k (k+P.length)).map f := by simp [slice]
  simp only [occ,Finset.mem_filter,Finset.mem_range,List.length_map,mp]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have hs:= congrArg List.length h
    simp only [List.length_map] at hs
    apply List.ext_getElem hs
    intro i hi hj
    have e := List.getElem_of_eq h (show i<((slice T k (k+P.length)).map f).length by simpa using hi)
    exact inj _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hi))) _
      (List.getElem_mem hj) (by simpa using e)
  · exact congrArg (List.map f)

end ExactPatternStream.Formal81HashProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream

theorem uniform_split {A B S : Type*} [Fintype A] [Fintype B] [Fintype S]
    (e : A×B ≃ S) (E : S→Prop) :
    unifProb E=(∑ a : A,unifProb (fun b : B => E (e (a,b))))/(Fintype.card A:ℝ) := by
  classical
  let val (s : S) : ℝ:=if E s then 1 else 0
  have hsum : (∑ s,val s)=∑ a : A,∑ b : B,val (e (a,b)) := by
    rw [←e.sum_comp val,Fintype.sum_prod_type]
  have hc : (Fintype.card S:ℝ)=(Fintype.card A:ℝ)*(Fintype.card B:ℝ) := by
    exact_mod_cast ((Fintype.card_congr e).symm.trans (Fintype.card_prod _ _))
  unfold unifProb
  simp_rw [Finset.natCast_card_filter]
  change (∑ s,val s)/_=(∑ a : A,(∑ b : B,val (e (a,b)))/_)/_
  rw [hsum,hc,←Finset.sum_div]; ring

theorem prefix_law {A : Type*} [Fintype A] [Nonempty A] {d n : ℕ} (h : d≤n)
    (E : (Fin d→A)→Prop) :
    unifProb (fun s : Fin n→A => E (fun j => s (Fin.castLE h j)))=unifProb E := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le h
  let e : (Fin t→A)×(Fin d→A) ≃ (Fin (d+t)→A):=(Equiv.prodComm _ _).trans (Fin.appendEquiv d t)
  rw [uniform_split e]
  have he (a : Fin t→A) (b : Fin d→A) : (fun j => e (a,b) (Fin.castLE h j))=b := by
    funext j; change Fin.append b a (Fin.castAdd t j)=b j; simp
  simp_rw [he]
  simp [Fintype.card_ne_zero]

abbrev SeedBlock (σ m : ℕ) := Fin (blockLen σ m) → ZMod (hashPrime (hashB σ m)) × ZMod (hashPrime (hashB σ m))

/-- An event may depend arbitrarily on every other block. The supplied estimate is
for the fresh uniform block with all those coordinates held fixed. -/
theorem fresh_block {σ m : ℕ} (i : Fin (m+2)) (E : Seeds σ m→Prop) (ε : ℝ)
    (h : ∀ ω : Seeds σ m,unifProb (fun s : SeedBlock σ m => E (Function.update ω i s))≤ε) :
    unifProb E≤ε := by
  classical
  let e:= (Equiv.prodComm _ _).trans (Equiv.funSplitAt i (SeedBlock σ m)).symm
  rw [uniform_split e]
  have bound (a : {j : Fin (m+2) // j≠i}→SeedBlock σ m) :
      unifProb (fun s : SeedBlock σ m => E (e (a,s)))≤ε := by
    have he (s : SeedBlock σ m) : e (a,s)=Function.update (e (a,0)) i s := by
      funext j; by_cases eqn : j=i
      · subst j; simp [e]
      · simp [e,Equiv.funSplitAt,Equiv.piSplitAt,eqn]
    have eqn : (fun s : SeedBlock σ m => E (e (a,s)))= (fun s => E (Function.update (e (a,0)) i s)) := funext (fun s => congrArg E (he s))
    rw [eqn]; exact h _
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr
  calc
    _ ≤ ∑ _a, ε := Finset.sum_le_sum (fun a _ => bound a)
    _ = _ := by simp [mul_comm]

theorem level_seed_law {σ m L : ℕ} (ω : Seeds σ m) (i : Fin (m+2))
    (h : hashRounds L (hashB σ m)≤blockLen σ m) (E : HSeed L (hashB σ m)→Prop) :
    unifProb (fun s : SeedBlock σ m => E (levelSeed (Function.update ω i s) i.val L))=unifProb E := by
  have he (s : SeedBlock σ m) : levelSeed (Function.update ω i s) i.val L=fun j => s (Fin.castLE h j) := by
    funext j
    simp only [levelSeed,dif_pos (And.intro i.isLt (j.isLt.trans_le h)),Function.update_self]
    rfl
  simp_rw [he]
  exact prefix_law h E

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

private theorem LevelDimensions_positions (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    ∀ j<B.length, (lvl B j).i=i+j ∧ j≤fuel ∧ (lvl B j).P.length≤P.length := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => intro j hj; have he : j=0 := by simpa [buildFrom] using hj
            subst j; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; cases j with
      | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
      | succ j =>
        obtain ⟨idn,lim,sz⟩:=ih _ _ _ _ _ _ _ _ _ _ j (Nat.lt_of_succ_lt_succ hj)
        have step:=parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP (trigger_parameters (labels P) hl hs).2.2
        exact ⟨idn.trans (by omega),by omega,sz.trans (by nlinarith)⟩

theorem dimensions (F : GroupHash) (P T : List ℕ) (i : ℕ) (hi : i≤topIndex (build F P T)) :
    let B:=build F P T
    (lvl B i).i=i ∧ topIndex B≤P.length+2 ∧ (lvl B i).P.length≤P.length+1 := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hh : topIndex B<B.length := by have:=List.length_pos_iff.mpr hn; unfold topIndex; omega
  have all:=LevelDimensions_positions F (P.length+2) 0 1 (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  have now:=all i (hi.trans_lt hh)
  exact ⟨by simpa [build] using now.1,(all _ hh).2.1,by simpa [build] using now.2.2⟩

theorem level_width_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤P.length)
    (j : ℕ) (hj : j≤topIndex (seededBuild P T ω)) :
    (lvl (seededBuild P T ω) j).w≤2^bigL σ P.length := by
  let B:=seededBuild P T ω
  have bound (r : ℕ) (hr : r≤topIndex B) : (lvl B r).w≤2^Formal81WeightProof.cost B r := by
    induction r with
    | zero =>
      rw [Formal81WeightProof.cost_zero,pow_zero]
      dsimp [B,seededBuild,build]; rw [buildFrom]; dsimp only
      split_ifs <;> exact le_rfl
    | succ r ih =>
      have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) r (show r<topIndex B by omega)
      have wnext : (lvl B (r+1)).w=(lvl B r).w*(lvl B r).g :=(parent_facts _ _ _ adj).width
      rw [wnext,Formal81WeightProof.cost,Finset.sum_range_succ,pow_add]
      exact Nat.mul_le_mul (ih (by omega)) (Nat.le_pow_clog (by decide) _)
  exact (bound j hj).trans (Nat.pow_le_pow_right (by decide) (Formal81WeightProof.cost_bound P T ω hm hj))

theorem rounds_le_blocks {d : ℕ} (hd : 2≤d) : roundsD d≤d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d=2
    · subst d
      exact (Nat.sInf_le (show (0:ℕ)∈{t | dNext^[t] 2=2} from rfl)).trans (by decide)
    have small : dNext d<d := by unfold dNext; omega
    have two : 2≤dNext d := by unfold dNext; omega
    have hit:=Formal81HashProof.rounds_reach _ two
    have mem : roundsD (dNext d)+1∈{t | dNext^[t] d=2} := by
      change dNext^[roundsD (dNext d)+1] d=2; rwa [Function.iterate_succ_apply]
    exact (Nat.sInf_le mem).trans (by have:=ih _ small two; omega)

theorem hashRounds_le_length (L b : ℕ) : hashRounds L b≤L := by
  unfold hashRounds
  split_ifs with h
  · omega
  · have hL : b<L := by omega
    have hb : 4≤b := by omega
    have hr:=rounds_le_blocks (d:=hashBlocks L b) (by have:=Formal81HashProof.at_least_three_blocks hL hb; omega)
    apply hr.trans
    let w:=hashQ b-1
    have hw : 1≤w := by dsimp [w,hashQ]; omega
    change (L+w-1)/w≤L
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    have hh:=Nat.le_mul_of_pos_right L hw
    rw [Nat.succ_mul]; omega

theorem seed_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) {i : ℕ}
    (hi : i<topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) i
    L.i<P.length+2 ∧ hashRounds (L.g*levelBits σ P.length L.i) (hashB σ P.length)≤blockLen σ P.length := by
  let L:=lvl (seededBuild P T ω) i
  have dim:=dimensions (seededF ω) (rawStr P) (rawStr T) i hi.le
  have hg:=(adjacent (seededF ω) (rawStr P) (rawStr T) i hi).span.trans dim.2.2
  have hs : L.g≤P.length+1 := by simpa [L,rawStr,seededBuild] using hg
  have hbits : levelBits σ P.length L.i≤Nat.clog 2 (σ+2)+hashB σ P.length+bCnt σ P.length+2 := by
    unfold levelBits; split <;> omega
  refine ⟨?_,(hashRounds_le_length _ _).trans (Nat.mul_le_mul (show L.g≤P.length+3 by omega) hbits)⟩
  change L.i<P.length+2
  rw [show L.i=i from dim.1]
  simpa [rawStr] using hi.trans_le dim.2.1

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

private theorem Exposure_group_congr (F G : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (e : F i=G i) :
    padGroup F i w u c v S A=padGroup G i w u c v S A := by
  have hd : parentNode F i u v c=parentNode G i u v c := by funext a; simp only [parentNode,e]
  simp only [padGroup,hd]

private theorem Exposure_active_cons {B : List Level} (L : Level) (h : B≠[]) (j : ℕ) :
    j+1<topIndex (L::B) ↔ j<topIndex B := by
  have hl:=List.length_pos_iff.mpr h; simp [topIndex]; omega

private theorem Exposure_expose_from (F G : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) (j : ℕ)
    (e : ∀ t, i≤t → t < i+j → F t=G t) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    let C:=buildFrom G fuel i w P AP T AT RP RT sP sT
    lvl B j=lvl C j ∧ (j<topIndex B ↔ j<topIndex C) := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT j with
  | zero => exact ⟨rfl,Iff.rfl⟩
  | succ fuel ih =>
    rw [buildFrom,buildFrom]; dsimp only
    split_ifs with hl hs
    · exact ⟨rfl,Iff.rfl⟩
    · exact ⟨rfl,Iff.rfl⟩
    · cases j with
      | zero =>
        refine ⟨rfl,?_⟩
        have length' (L : Level) {B : List Level} (h : B≠[]) : 0<topIndex (L::B) := by
          simpa [topIndex] using List.length_pos_iff.mpr h
        exact iff_of_true (length' _ (by apply buildFrom_ne_nil)) (length' _ (by apply buildFrom_ne_nil))
      | succ j =>
        let u:=(labels P).getD 1 default
        let c:=runLength (labels P) u
        let v:=(labels P).getD (c+1) default
        have ef:=e i le_rfl (by omega)
        rw [Exposure_group_congr F G i w u c v P AP ef,Exposure_group_congr F G i w u c v T AT ef]
        let p:=padGroup G i w u c v P AP
        let t:=padGroup G i w u c v T AT
        have tail:=ih (i+1) (w*(c+2)) p.2.2.2.2.1 p.2.2.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 p.2.2.2.2.2.2 t.2.2.2.2.2.2 (p.2.2.2.2.2.2++sP) (t.2.2.2.2.2.2++sT) j (fun t h1 h2 => e t (by omega) (by omega))
        refine ⟨tail.1,?_⟩
        rw [Exposure_active_cons _ (by apply buildFrom_ne_nil),Exposure_active_cons _ (by apply buildFrom_ne_nil)]
        exact tail.2

theorem expose_seed {σ m : ℕ} (P T : List ℕ) (ω ξ : Seeds σ m) (i : ℕ)
    (e : ∀ a : Fin (m+2), a.val < i → ω a=ξ a) :
    let B:=build (seededF ω) P T
    let C:=build (seededF ξ) P T
    lvl B i=lvl C i ∧ (i<topIndex B ↔ i<topIndex C) := by
  apply Exposure_expose_from
  intro t _ ht
  have h (L : ℕ) : levelSeed ω t L=levelSeed ξ t L := by
    funext r; unfold levelSeed; split <;> first | rfl | rw [e _ (by simpa using ht)]
  funext u v c g; simp only [seededF,h]

theorem next_exposure {L D U : Level} {F G : GroupHash} (a : Adjacent F L D) (b : Adjacent G L U) (τ : ℝ) :
    D.mi=U.mi ∧ D.T.length=U.T.length ∧ D.Ai=U.Ai ∧ D.Wi τ=U.Wi τ := by
  have h:=parent_facts F L D a
  have k:=parent_facts G L U b
  have mt : D.mi=U.mi := by simp only [Level.mi,h.plen,k.plen]
  have tt:=h.tlen.trans k.tlen.symm
  refine ⟨mt,tt,?_,?_⟩
  · simp only [Level.Ai,tt,h.bits,k.bits]
  · simp only [Level.Wi,Level.e,tt,mt,h.width,k.width,h.text,k.text,h.remainder,k.remainder]

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream

inductive Coded (σ m : ℕ) : ℕ → Label → Prop where
  | raw {a} (h : a<σ) : Coded σ m 0 (.raw a)
  | guard : Coded σ m 0 .guard
  | marker (i) : Coded σ m i (.marker i)
  | node {i y z a} (hw : y.length=hashB σ m) (hm : z.1<2^(kCnt σ m+1))
      (he : z.2<2^expBits σ m) : Coded σ m (i+1) (.node y z a)

theorem code_width {σ m i : ℕ} {l : Label} (h : Coded σ m i l) :
    (codeLabel σ m i l).length=levelBits σ m i := by
  cases h with
  | raw | guard => simp [codeLabel,natBits]
  | marker i => cases i <;> simp [codeLabel,levelBits,natBits] <;> omega
  | node hw _ _ => simp [codeLabel,codeCnt,bCnt,natBits,levelBits,hw]; omega

theorem counter_fields {σ m : ℕ} {z : ℕ×ℕ} (h : IsCounter (kCnt σ m) z)
    (hv : val z≤2^bigL σ m) : z.1<2^(kCnt σ m+1) ∧ z.2<2^expBits σ m := by
  refine ⟨h.1,?_⟩
  have hb : bigL σ m+1≤2^expBits σ m := Nat.le_pow_clog (by decide) _
  by_cases hz : z.1=0
  · have he:=h.2 (by rw [hz]; positivity); omega
  · have le : 2^z.2≤val z := by unfold val; exact Nat.le_mul_of_pos_left _ (by omega)
    have exp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (le.trans hv)
    omega

private theorem LabelCode_cnt_inj {σ m : ℕ} {u v : ℕ×ℕ}
    (hu : u.1<2^(kCnt σ m+1)) (hv : v.1<2^(kCnt σ m+1))
    (hu' : u.2<2^expBits σ m) (hv' : v.2<2^expBits σ m) (h : codeCnt σ m u=codeCnt σ m v) : u=v := by
  let k:=kCnt σ m+1
  have len (a : ℕ) : (natBits k a).length=k := by simp [natBits]
  have left:=congrArg (List.take k) h
  change (natBits k u.1++_).take k=(natBits k v.1++_).take k at left
  rw [List.take_left' (len _),List.take_left' (len _)] at left
  have fst:=Formal81HashProof.natBits_injective hu hv left
  apply Prod.ext fst
  unfold codeCnt at h; rw [fst] at h
  exact Formal81HashProof.natBits_injective hu' hv' (List.append_cancel_left h)

theorem code_injective {σ m i : ℕ} {a b : Label} (ha : Coded σ m i a) (hb : Coded σ m i b)
    (h : codeLabel σ m i a=codeLabel σ m i b) : a=b := by
  have cap : σ+2≤2^levelBits σ m 0 := Nat.le_pow_clog (by decide) _
  cases i with
  | zero =>
    cases ha <;> cases hb <;> simp only [codeLabel,if_pos rfl] at h <;>
      first | rfl | (have e:=Formal81HashProof.natBits_injective (by omega) (by omega) h; first | omega | exact congrArg Label.raw e)
  | succ i =>
    cases ha with
    | marker => cases hb <;> simp_all [codeLabel]
    | @node _ y z α hy hm he =>
      cases hb with
      | marker => simp [codeLabel] at h
      | @node _ y' z' α' hy' hm' he' =>
        simp only [codeLabel,Nat.succ_ne_zero,if_false,List.cons.injEq,true_and] at h
        have ha : α=α' := by
          have hh:=congrArg List.getLast? h; simpa using hh
        subst α'
        have hmid:=List.append_cancel_right h
        have hyz:=congrArg (List.take (hashB σ m)) hmid
        rw [List.take_left' hy,List.take_left' hy'] at hyz
        subst y'
        have hz:=LabelCode_cnt_inj hm hm' he he' (List.append_cancel_left hmid)
        subst z'; rfl

theorem key_width {σ m i : ℕ} (G : List Label) (h : ∀ a∈G,Coded σ m i a) :
    (keyOf σ m i G).length=G.length*levelBits σ m i := by
  induction G with
  | nil => simp [keyOf]
  | cons a G ih =>
    simp only [keyOf,List.flatMap_cons,List.length_append,List.length_cons]
    rw [code_width (h a (.head _)),←keyOf,ih (fun b hb => h b (.tail _ hb)),Nat.succ_mul]
    omega

theorem key_injective {σ m i : ℕ} {A B : List Label}
    (len : A.length=B.length) (ha : ∀ a∈A,Coded σ m i a) (hb : ∀ b∈B,Coded σ m i b)
    (eqn : keyOf σ m i A=keyOf σ m i B) : A=B := by
  induction A generalizing B with
  | nil => simpa using len.symm
  | cons a A ih =>
    cases B with
    | nil => simp at len
    | cons b B =>
      change codeLabel σ m i a++keyOf σ m i A=codeLabel σ m i b++keyOf σ m i B at eqn
      have h:=congrArg (List.take (levelBits σ m i)) eqn
      rw [List.take_left' (code_width (ha a (.head _))),List.take_left' (code_width (hb b (.head _)))] at h
      have h':=code_injective (ha _ (.head _)) (hb _ (.head _)) h
      subst b
      exact congrArg (List.cons a) (ih (by simpa using len) (fun x hx => ha x (.tail _ hx))
        (fun y hy => hb y (.tail _ hy)) (List.append_cancel_left eqn))

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

theorem expand_coded (σ m i w : ℕ) (S : List ParseTree) (ρ : ℕ→ℕ) (h : ∀ z∈S,Coded σ m i z.label) :
    ∀ z∈expand S ρ (.padding i w),Coded σ m i z.label := by
  intro z hz
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz
  split
  · rename_i a he
    have ha:=List.mem_of_find?_eq_some he; simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact .marker i

private theorem ReachableCodes_parents_coded {σ m : ℕ} (ω : Seeds σ m) (i w c : ℕ) (u v : Label) (S : List ParseTree)
    (A : List Bool) (h : ∀ z∈S,Coded σ m i z.label) (d : ℕ)
    (sized : ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,
      Formal81WeightProof.Accurate σ m d z ∧ wt z.leaves≤2^bigL σ m) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,Coded σ m (i+1) z.label := by
  let H:=paddedNodes S A i w u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  intro z hz
  obtain ⟨acc,small⟩:=sized z hz
  change z∈(List.range (Z.length/g)).map (fun j => parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
  have span : (j+1)*g≤Z.length := (Nat.mul_le_mul_right g (List.mem_range.mp hj)).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  let X:=G.map (fun a => a.2.label)
  have len : X.length=g := by simp [X,G,slice,Nat.add_mul] at span ⊢; omega
  have legal : ∀ l∈X,Coded σ m i l := by
    intro l hl; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
    have ha' : a∈Z:=List.mem_of_mem_drop (List.mem_of_mem_take ha)
    exact expand_coded σ m i w S _ h _ (List.of_mem_zip ha').2
  have keylen : (keyOf σ m i X).length=g*levelBits σ m i := (key_width X legal).trans (by rw [len])
  let z:=sumK (kCnt σ m) (X.map (cntOf σ m))
  have hlower : val z≤wt (parentNode (seededF ω) i u v c G).leaves := by exact_mod_cast acc.2.1
  have hf:=counter_fields (show IsCounter (kCnt σ m) z from acc.1) (hlower.trans small)
  exact Coded.node (Formal81HashProof.hash_width _ _ _ _ keylen) hf.1 hf.2

set_option maxHeartbeats 600000 in
theorem levels_coded {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤P.length)
    (j : ℕ) (hj : j≤topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) j
    (∀ z∈L.P,Coded σ P.length j z.label) ∧ ∀ z∈L.T,Coded σ P.length j z.label := by
  let m:=P.length
  let B:=seededBuild P T ω
  have hs : 1≤σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : 0<Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  have hB : B≠[] := by apply buildFrom_ne_nil
  have hlast : topIndex B<B.length := by have:=List.length_pos_iff.mpr hB; unfold topIndex; omega
  obtain ⟨hp,ht⟩:=Formal81WeightProof.initial_ok σ m (rawStr P) (rawStr T)
  have ha:=Formal81WeightProof.levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _ (false :: List.replicate ((rawStr P).length+1) true)
    _ (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht
  have accur (r : ℕ) (hr : r≤topIndex B) :=
    ha r (hr.trans_lt hlast)
  have start (S : List (Fin σ)) : ∀ z∈(rawStr S).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
    intro z hz; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp ha; exact .raw b.isLt
  induction j with
  | zero =>
    have hP : ∀ z∈ParseTree.base .guard false :: (rawStr P).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
      intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact .guard
      · exact start P _ hz
    unfold seededBuild build; rw [buildFrom]; dsimp only; split_ifs <;> exact ⟨hP,start T⟩
  | succ j ih =>
    let L:=lvl B j
    let D:=lvl B (j+1)
    have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) j (show j<topIndex B from hj)
    have ind : L.i=j := (dimensions (seededF ω) (rawStr P) (rawStr T) j (Nat.le_of_lt hj)).1
    obtain ⟨pc,tc⟩:=ih (Nat.le_of_lt hj)
    have shape:=reachable_shape (seededF ω) (rawStr P) (rawStr T) (j+1) hj
    have width:=level_width_bound P T ω hm (j+1) hj
    have small (z : ParseTree) (hz : z.leaves.length=D.w) : wt z.leaves≤2^bigL σ m :=
      (List.length_filter_le _ _).trans (hz.le.trans width)
    have raw:=accur (j+1) hj
    change Adjacent (seededF ω) L D at adj
    change (∀ z∈L.P,Coded σ m j z.label) at pc
    change (∀ z∈L.T,Coded σ m j z.label) at tc
    have pnext:=adj.next.pat
    have tnext:=adj.next.txt
    change D.P=_ at pnext; change D.T=_ at tnext
    change (∀ z∈D.P,Coded σ m (j+1) z.label) ∧ ∀ z∈D.T,Coded σ m (j+1) z.label
    rw [←ind] at pc tc ⊢
    constructor
    · rw [pnext]; apply ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.P L.AP pc (0+Formal81WeightProof.cost B (j+1))
      intro z hz; rw [←pnext] at hz; exact ⟨raw.1 z hz,small z (shape.1.width z hz)⟩
    · rw [tnext]; apply ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.T L.AT tc (0+Formal81WeightProof.cost B (j+1))
      intro z hz; rw [←tnext] at hz; exact ⟨raw.2 z hz,small z (shape.2.width z hz)⟩

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81HashProof
open ExactPatternStream

private def HashCollision_symbol (L b : ℕ) (x : List Bool) (j : Fin (hashBlocks L b)) : ZMod (hashPrime b) :=
  (hashPhi L b x).getD j.val 0

private theorem HashCollision_symbol_spec (L b : ℕ) (x : List Bool) : List.ofFn (HashCollision_symbol L b x)=hashPhi L b x := by
  have h : (hashPhi L b x).length=hashBlocks L b := by simp [hashPhi]
  apply List.ext_getElem (by simpa using h.symm)
  intro j _ hj
  simp [HashCollision_symbol,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

private theorem HashCollision_law_dimension {S : Type} [Fintype S] (E : List S→Prop) {d t : ℕ} (he : d=t) :
    unifProb (fun s : Fin d→S => E (List.ofFn s))=unifProb (fun s : Fin t→S => E (List.ofFn s)) := by
  subst t; rfl

/-- The collision law for the actual seeded bit hash in the projection case, before
simplifying the dimension and prime in the analytic bound. -/
theorem projection_collision : ∃ K : ℝ, ∀ L b : ℕ, b<L → 4≤b → ∀ P T : List (List Bool),
    1≤P.length → P.length≤T.length → (∀ x∈P,x.length=L) → (∀ x∈T,x.length=L) →
    unifProb (fun s : HSeed L b => occ P T≠occ (P.map (hashEval L b s)) (T.map (hashEval L b s))) ≤
      K*((T.length:ℝ)/P.length)*Real.logb 2 (hashBlocks L b)*Real.logb 2 ((P.length:ℝ)*hashBlocks L b)/(hashPrime b) := by
  classical
  obtain ⟨K,hK⟩:=lemma_7_3
  refine ⟨K,?_⟩
  intro L b hL hb P T hP hT wP wT
  let F:=ZMod (hashPrime b)
  let d:=hashBlocks L b
  let D:=roundsD d
  let vec:=HashCollision_symbol L b
  let X:=P.map vec
  let Y:=T.map vec
  let apply (s : List (F×F)) (x : List Bool) := hashPsi b (applyRounds s (hashPhi L b x))
  let E (s : List (F×F)) := occ P T≠occ (P.map (apply s)) (T.map (apply s))
  have hD : hashRounds L b=D := by simp [hashRounds,hL.not_ge,show ¬b≤3 by omega,D,d]
  have heval (s : HSeed L b) : hashEval L b s=apply (List.ofFn s) := by
    funext x; simp [hashEval,hL.not_ge,show ¬b≤3 by omega,apply]
  have hvec : occ X Y=occ P T := occ_faithful vec P T (by
    intro x hx y hy he
    apply phi_inj hb (wT x hx) (wP y hy)
    rw [←HashCollision_symbol_spec L b x,←HashCollision_symbol_spec L b y]; exact congrArg List.ofFn he)
  have hd : 3≤d := at_least_three_blocks hL hb
  have width (s : Fin D→F×F) (x : Fin d→F) : (rs s x).length=2 := by
    simpa [rs,rounds_len,D] using rounds_reach d (by omega)
  have hmap (s : Fin D→F×F) (U : List (List Bool)) :
      U.map (apply (List.ofFn s))=(((U.map vec).map (rs s)).map (hashPsi b)) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro a _
    change hashPsi b (applyRounds (List.ofFn s) (hashPhi L b a)) =
      hashPsi b (applyRounds (List.ofFn s) (List.ofFn (HashCollision_symbol L b a)))
    rw [HashCollision_symbol_spec]
  have hevent (s : Fin D→F×F) : E (List.ofFn s) ↔ occ X Y≠occ (X.map (rs s)) (Y.map (rs s)) := by
    dsimp only [E]
    rw [hmap,hmap]
    have hpsi := occ_faithful (hashPsi b) (X.map (rs s)) (Y.map (rs s)) (by
      intro x hx y hy e
      obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
      obtain ⟨b',_,rfl⟩:=List.mem_map.mp hy
      exact psi_inj hb _ _ (width s a) (width s b') e)
    change (occ P T≠occ ((X.map (rs s)).map _) ((Y.map (rs s)).map _)) ↔ _
    rw [hpsi,hvec]
  have hbnd := hK F d X Y hd (by simpa [X] using hP) (by simpa [X,Y] using hT)
  have eq0 : (fun s : HSeed L b => occ P T≠occ (P.map (hashEval L b s)) (T.map (hashEval L b s))) =
      (fun s : HSeed L b => E (List.ofFn s)) := by funext s; rw [heval]
  rw [eq0,HashCollision_law_dimension E hD,show (fun s : Fin D→F×F => E (List.ofFn s))=
    (fun s => occ X Y≠occ (X.map (rs s)) (Y.map (rs s))) from funext (fun s => propext (hevent s))]
  simpa [F,d,X,Y,ZMod.card] using hbnd

end ExactPatternStream.Formal81HashProof

namespace ExactPatternStream.Formal81HashProof
open ExactPatternStream

private theorem HashRate_log_compare {x v : ℝ} (hx : 0 < x) (hv : 2 ≤ v) (he : x ≤ 8*v) :
    Real.logb 2 x ≤ 4*Real.logb 2 v := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have hv' : 1 ≤ Real.logb 2 v := by
    simpa [Real.logb_self_eq_one h2] using Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ) < 2) hv
  have h:=Real.logb_le_logb_of_le h2 hx he
  rw [Real.logb_mul (by norm_num) (by linarith : v≠0)] at h
  have he8 : Real.logb 2 (8:ℝ)=3 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.logb_pow,Real.logb_self_eq_one h2]; norm_num
  linarith

theorem hash_factors {L b m : ℕ} (hL : b < L) (hb : 4 ≤ b) (hm : 1 ≤ m) :
    let v:=(2:ℝ)+(m:ℝ)*L/b
    Real.logb 2 (hashBlocks L b) ≤ 4*Real.logb 2 v ∧
    Real.logb 2 ((m:ℝ)*hashBlocks L b) ≤ 4*Real.logb 2 v ∧
    (2:ℝ)^((b:ℝ)/2) ≤ 4*(hashPrime b:ℝ) := by
  let w:=hashQ b-1
  let d:=hashBlocks L b
  have hwb : b ≤ 5*w := by dsimp [w,hashQ]; omega
  have hdw : d*w ≤ L+w := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)  -- ceiling numerator
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbR : (b:ℝ) ≤ 5*w := by exact_mod_cast hwb
  have hdR : (d:ℝ)*w ≤ (L:ℝ)+w := by exact_mod_cast hdw
  have hwr : (0:ℝ) < w := by exact_mod_cast (by dsimp [w,hashQ]; omega : 0 < w)
  have hdim : (d:ℝ) ≤ 1+5*(L:ℝ)/b := by
    have h0 : (0:ℝ) ≤ L := by positivity
    have h1 : (0:ℝ) ≤ d-1 := by
      have h:=at_least_three_blocks hL hb
      have h' : (3:ℝ) ≤ d := by exact_mod_cast h
      linarith
    rw [←sub_le_iff_le_add',le_div_iff₀ hb0]
    nlinarith [mul_le_mul_of_nonneg_right hbR h1]
  let v:=(2:ℝ)+(m:ℝ)*L/b
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hLR : (b:ℝ) ≤ L := by exact_mod_cast hL.le
  have hv : 2 ≤ v := by dsimp [v]; exact le_add_of_nonneg_right (by positivity)
  have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d from lt_of_lt_of_le (by decide) (at_least_three_blocks hL hb))
  have hmpos : (0:ℝ)  <  m := by linarith
  have hmul : (m:ℝ)*d ≤ 8*v := by
    have h1:=mul_le_mul_of_nonneg_left hdim hmpos.le
    have hm1 : (m:ℝ) ≤ (m:ℝ)*L/b := (le_div_iff₀ hb0).mpr (mul_le_mul_of_nonneg_left hLR hmpos.le)
    dsimp [v]; calc
      _  ≤ m*(1+5*(L:ℝ)/b) := h1
      _ = m+5*((m:ℝ)*L/b) := by ring
      _  ≤ _ := by linarith
  refine ⟨HashRate_log_compare hdpos hv ((le_mul_of_one_le_left hdpos.le hmR).trans hmul),
    HashRate_log_compare (mul_pos hmpos hdpos) hv hmul,?_⟩
  let q:=hashQ b-1
  have heNat : b ≤ 2*(q+2) := by dsimp [q,hashQ]; omega
  have he : (b:ℝ)/2 ≤ ((q+2:ℕ):ℝ) := by
    have h : (b:ℝ) ≤ 2*((q:ℝ)+2) := by exact_mod_cast heNat
    push_cast; linarith
  calc
    _  ≤ (2:ℝ)^((q+2:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = 4*(2:ℝ)^q := by rw [Real.rpow_natCast,pow_add]; ring
    _  ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (prime_interval b hb).1) (by norm_num)

end ExactPatternStream.Formal81HashProof

namespace ExactPatternStream.Formal81HashProof
open ExactPatternStream

private theorem HashBound_bound_algebra (K R x y v p den : ℝ) (hR : 0≤R) (hx : 0≤x) (hy : 0≤y)
    (hv : 0≤v) (hp : 0<p) (hden : 0<den) (h₁ : x≤4*v) (h₂ : y≤4*v) (h₃ : den≤4*p) :
    K*R*x*y/p≤64*(|K|+1)*R*v^2/den := by
  rw [div_le_div_iff₀ hp hden]
  have e1 : K*R*x*y ≤ (|K|+1)*R*(4*v)*(4*v) := by
    gcongr
    linarith [le_abs_self K]
  calc
    _ ≤ ((|K|+1)*R*(4*v)*(4*v))*(4*p) :=
      (mul_le_mul_of_nonneg_right e1 hden.le).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
    _ = _ := by ring

theorem bit_hash_bound : ∃ K : ℝ, 4≤K ∧ ∀ L b : ℕ, 0<L → 0<b →
    ∀ P T : List (List Bool), 1≤P.length → P.length≤T.length →
    (∀ x∈P,x.length=L) → (∀ x∈T,x.length=L) →
    (∀ s : HSeed L b, occ P T⊆occ (P.map (hashEval L b s)) (T.map (hashEval L b s))) ∧
    unifProb (fun s : HSeed L b => occ P T≠occ (P.map (hashEval L b s)) (T.map (hashEval L b s))) ≤
      K*((T.length:ℝ)/P.length)*Real.logb 2 (2+(P.length:ℝ)*L/b)^2/(2:ℝ)^((b:ℝ)/2) := by
  classical
  obtain ⟨K,hK⟩:=projection_collision
  let K':=64*(|K|+1)
  have hk : 4≤K' := by dsimp [K']; linarith [abs_nonneg K]
  refine ⟨K',hk,?_⟩
  intro L b _ hbp P T hm hmn hp ht
  let R:=(T.length:ℝ)/P.length
  let V:=(2:ℝ)+(P.length:ℝ)*L/b
  let v:=Real.logb 2 V
  let den:=(2:ℝ)^((b:ℝ)/2)
  have denpos : 0<den := by dsimp [den]; positivity
  have mpos : (0:ℝ)<P.length := by exact_mod_cast hm
  have hR : 1≤R := by apply (one_le_div mpos).mpr; exact_mod_cast hmn
  have hV : 2≤V := by dsimp [V]; exact le_add_of_nonneg_right (by positivity)
  have hv : 1≤v := by
    simpa [v,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) hV
  constructor
  · intro s k hk
    simp only [occ,Finset.mem_filter,Finset.mem_range,List.length_map] at hk ⊢
    refine ⟨hk.1,?_⟩; simpa [slice] using congrArg (List.map (hashEval L b s)) hk.2
  · change _≤K'*R*v^2/den
    by_cases fit : L≤b
    · have good (s : HSeed L b) : occ (P.map (hashEval L b s)) (T.map (hashEval L b s))=occ P T := by
        apply occ_faithful
        intro x hx y hy eqn
        simpa [hashEval,fit] using eqn
      have zero : unifProb (fun s : HSeed L b => occ P T≠occ (P.map (hashEval L b s)) (T.map (hashEval L b s)))=0 := by
        simp [unifProb,good]
      rw [zero]; positivity
    by_cases small : b≤3
    · have trivial (E : HSeed L b→Prop) : unifProb E≤1 := by
        unfold unifProb
        apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
        exact_mod_cast Finset.card_le_univ _
      apply (trivial _).trans
      have hden : den≤4 := by
        have hb : (b:ℝ)≤3 := by exact_mod_cast small
        calc
          _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = _ := by norm_num
      apply (one_le_div denpos).mpr
      calc
        _ ≤ 4*1*(1:ℝ)^2 := by simpa using hden
        _ ≤ _ := by gcongr
    have hb4 : 4≤b := by omega
    let d:=hashBlocks L b
    have hd : 3≤d := at_least_three_blocks (by omega) hb4
    have hdR : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
    have hmd : (1:ℝ)≤(P.length:ℝ)*d := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) hdR
    obtain ⟨h₁,h₂,h₃⟩:=hash_factors (L:=L) (b:=b) (m:=P.length) (by omega) hb4 hm
    exact (hK L b (by omega) hb4 P T hm hmn hp ht).trans
      (HashBound_bound_algebra K R _ _ v (hashPrime b) den (by linarith) (Real.logb_nonneg (by norm_num) hdR)
        (Real.logb_nonneg (by norm_num) hmd) (by linarith) (by exact_mod_cast (hashPrime_prime b).pos)
        denpos h₁ h₂ h₃)

end ExactPatternStream.Formal81HashProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

private theorem PadCompare_card_other {A : Type*} [DecidableEq A] (W : List A) (z : A) :
    ((Finset.range W.length).filter (fun j => W.getD j z≠z)).card=(erase W z).length := by
  induction W with
  | nil => simp [erase]
  | cons a xs ih =>
    simp only [Finset.card_filter,List.length_cons,Finset.sum_range_succ'] at *
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    by_cases ha : a=z <;> simp [erase,List.filter_cons,ha,Nat.add_comm]

theorem pad_support {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) (j : ℕ)
    (hval : (pad S C u c v z).1.getD j z≠z) :
    ∃ k<S.length, padRho S C u c v k=j := by
  classical
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let M:=(Finset.range W.length).filter (fun i => W.getD i z≠z)
  have hr : StrictMono r := rho_strict ..
  have len : W.length=r S.length := (pad_sizes S C u v z c hne).1
  have hsub : (Finset.range S.length).image r⊆M := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    have he:=Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hr he).trans_eq len.symm),?_⟩
    have e:=copied_symbol S C u v z c k hne he
    change W.getD (r k) z=S.getD k z at e
    rw [e]; simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he] using
      (show S[k]≠z by rintro eqn; exact hz (eqn ▸ List.getElem_mem he))
  have hcard : M.card=S.length := (PadCompare_card_other W z).trans (congrArg List.length (unpad_symbols S C u v z c hne hz))
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [hcard,Finset.card_image_of_injective _ hr.injective,Finset.card_range])
  have hj : j<W.length := by
    by_contra! h
    change W.getD j z≠z at hval
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h] at hval
  have hm : j∈M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hval⟩
  rw [←he] at hm
  obtain ⟨k,hk,eqn⟩:=Finset.mem_image.mp hm
  exact ⟨k,Finset.mem_range.mp hk,eqn⟩

theorem padded_labels (S : List ParseTree) (C : List Bool) (u v : Label) (c i w : ℕ)
    (hne : u≠v) (hz : Label.marker i∉labels S) :
    labels (paddedNodes S C i w u c v)=(pad (labels S) C u c v (.marker i)).1 := by
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  let W:=(pad (labels S) C u c v (.marker i)).1
  have hr : StrictMono r := rho_strict ..
  have lh : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have lw : W.length=r S.length := by simpa [labels,r,W] using (pad_sizes (labels S) C u v (.marker i) c hne).1
  change labels H=W
  apply List.ext_getElem (by simp [labels,lh,lw])
  intro j hj hy
  have hj' : j<H.length := by simpa [labels] using hj
  by_cases hit : ∃ k<S.length, r k=j
  · obtain ⟨k,hk,rfl⟩:=hit
    have hsym:=copied_symbol (labels S) C u v (.marker i) c k hne (by simpa [labels] using hk)
    have htree:=expand_eq S r (.padding i w) hr hk
    change H.getD (r k) (.padding i w)=S.getD k (.padding i w) at htree
    change W.getD (r k) (.marker i)=(labels S).getD k (.marker i) at hsym
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hk,
      Option.getD_some] at htree
    simpa [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy,
      List.getElem?_eq_getElem hk,htree] using hsym.symm
  · have other:=expand_other S r (.padding i w) j (fun k hk eqn => hit ⟨k,hk,eqn⟩)
    change H.getD j (.padding i w)=.padding i w at other
    have hsym : W.getD j (.marker i)=.marker i := by
      by_contra hn
      obtain ⟨k,hk,he⟩:=pad_support (labels S) C u v (.marker i) c hne hz j hn
      exact hit ⟨k,by simpa [labels] using hk,he⟩
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some] at other
    simpa [labels,other,ParseTree.label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy] using hsym.symm

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

theorem pad_as_expand {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) :
    (pad S C u c v z).1=expand S (padRho S C u c v) z := by
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let H:=expand S r z
  have lh : H.length=r S.length := by simp [H,expand]
  change W=H
  apply List.ext_getElem ((pad_sizes S C u v z c hne).1.trans lh.symm)
  intro j hj hk
  change j<W.length at hj
  suffices W.getD j z=H.getD j z by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using this
  by_cases hit : ∃ k<S.length,r k=j
  · obtain ⟨k,hi,rfl⟩:=hit
    exact (copied_symbol S C u v z c k hne hi).trans (expand_eq S r z (rho_strict ..) hi).symm
  have he:=expand_other S r z j (fun k hk e => hit ⟨k,hk,e⟩)
  apply Eq.trans _ he.symm
  by_contra! h
  exact hit (pad_support S C u v z c hne hz j h)

theorem erase_before {A : Type*} [DecidableEq A] (S : List A) (r : ℕ→ℕ) (z : A) (q : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hz : z∉S) (hq : q≤S.length) :
    erase ((expand S r z).take (r q)) z=S.take q := by
  induction q with
  | zero => simp [h0,erase]
  | succ q ih =>
    have hlt : q<S.length := hq
    have he:=position_split S r hr z q hlt
    rw [prefix_split _ (r q) (r (q+1)) (hr.monotone (by omega)),he,List.take_succ_eq_append_getElem hlt]
    have hh:=ih hlt.le
    have hne : S[q]≠z := by intro e; exact hz (e ▸ List.getElem_mem hlt)
    simpa [erase,List.filter_append,List.filter_cons,List.filter_replicate,hne] using congrArg (· ++ [S[q]]) hh

theorem erase_aligned {A : Type*} [DecidableEq A] (S : List A) (r : ℕ→ℕ) (z : A) (a q : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hz : z∉S) (ha : a≤q) (hq : q≤S.length) :
    erase (slice (expand S r z) (r a) (r q)) z=slice S a q := by
  have h:=erase_before S r z q hr h0 hz hq
  rw [prefix_split (expand S r z) (r a) (r q) (hr.monotone ha),prefix_split S a q ha] at h
  change (erase ((expand S r z).take (r a)++slice (expand S r z) (r a) (r q)) z)=_ at h
  have e : erase ((expand S r z).take (r a)++slice (expand S r z) (r a) (r q)) z =
    erase ((expand S r z).take (r a)) z ++ erase (slice (expand S r z) (r a) (r q)) z := by simp [erase]
  rw [e,erase_before S r z a hr h0 hz (ha.trans hq)] at h
  exact List.append_cancel_left h

theorem slices_append {A : Type*} (S : List A) {a b c : ℕ} (ha : a≤b) (hb : b≤c) :
    slice S a b++slice S b c=slice S a c := by
  unfold slice
  conv_rhs => rw [show c-a=(b-a)+(c-b) by omega,List.take_add,List.drop_drop,Nat.add_sub_of_le ha]

theorem window_origin (r : ℕ→ℕ) (n a b : ℕ) (hr : StrictMono r) (ha : r a≤b) (hb : b≤r n) :
    ∃ q, a≤q ∧ q≤n ∧ b≤r q ∧ (∀ k<q, r k<b) := by
  have hex : ∃ j,b≤r j := ⟨n,hb⟩
  let q:=Nat.find hex
  have hq : b≤r q := Nat.find_spec hex
  refine ⟨q,hr.le_iff_le.mp (ha.trans hq),Nat.find_min' hex hb,hq,?_⟩
  intro k hk
  exact lt_of_not_ge (Nat.find_min hex hk)

theorem trailing_padding {A : Type*} (S : List A) (r : ℕ→ℕ) (z : A) (q b : ℕ)
    (hr : StrictMono r) (hq : q≤S.length) (hb : b≤r q) (hmin : ∀ k<q,r k<b) :
    slice (expand S r z) b (r q)=List.replicate (r q-b) z := by
  let H:=expand S r z
  have hm : r q≤H.length := by simpa [H,expand] using hr.monotone hq
  change slice H b (r q)=_
  apply List.ext_getElem (by simp [slice]; omega)
  intro k hk _
  have hl : b+k<r q := by simp [slice] at hk; omega
  have h:=expand_other S r z (b+k) (by
    intro j _ e
    have hj : j<q := hr.lt_iff_lt.mp (e.trans_lt hl)
    have := hmin j hj; omega)
  change H.getD (b+k) z=z at h
  simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hl.trans_le hm)] using h

theorem erase_window {A : Type*} [DecidableEq A] (S : List A) (r : ℕ→ℕ) (z : A) (a q b : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hz : z∉S) (ha : r a≤b) (hb : b≤r q)
    (hq : q≤S.length) (hmin : ∀ k<q,r k<b) :
    erase (slice (expand S r z) (r a) b) z=slice S a q := by
  have h:=erase_aligned S r z a q hr h0 hz (hr.le_iff_le.mp (ha.trans hb)) hq
  rw [←slices_append _ ha hb,trailing_padding S r z q b hr hq hb hmin] at h
  simpa [erase,List.filter_replicate] using h

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

private theorem BlockCollision_prob_cover {S : Type*} [Fintype S] (E A B : S→Prop)
    (cover : ∀ s,E s→A s ∨ B s) : unifProb E≤unifProb A+unifProb B := by
  classical
  unfold unifProb
  rw [←add_div,←Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ((Finset.card_le_card (show Finset.univ.filter E⊆(Finset.univ.filter A)∪(Finset.univ.filter B) by
    intro s hs; simpa using cover s (Finset.mem_filter.mp hs).2)).trans (Finset.card_union_le _ _))

theorem list_union {S : Type*} [Fintype S] {A : Type*} (zs : List A) (E : A→S→Prop) (ε : ℝ)
    (h : ∀ z∈zs, unifProb (E z)≤ε) : unifProb (fun s => ∃ z∈zs,E z s)≤zs.length*ε := by
  induction zs with
  | nil => simp [unifProb]
  | cons z zs ih =>
    have he:=BlockCollision_prob_cover (fun s => ∃ a∈z::zs,E a s) (E z) (fun s => ∃ a∈zs,E a s) (by
      rintro s ⟨a,ha,hit⟩
      rcases List.mem_cons.mp ha with rfl|hm
      · exact Or.inl hit
      · exact Or.inr ⟨a,hm,hit⟩)
    have ht:=ih (fun a ha => h a (.tail _ ha))
    have hh:=h z (.head _)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]; linarith

def KeyBad (f : List Bool→List Bool) (P T : List (List Bool)) (x : ℕ) :=
  slice T x (x+P.length)≠P ∧ (slice T x (x+P.length)).map f=P.map f

private theorem BlockCollision_in_block {A : Type*} (T : List A) (z x m : ℕ) (hz : z≤x) (hx : x≤z+m) :
    slice (slice T z (z+2*m)) (x-z) (x-z+m)=slice T x (x+m) := by
  unfold slice
  simp only [Nat.add_sub_cancel_left,List.drop_take,List.drop_drop,List.take_take,Nat.add_sub_of_le hz]
  congr 1
  omega

theorem hash_block_cover : ∃ K : ℝ, 4≤K ∧ ∀ L b : ℕ, 0<L → 0<b →
    ∀ (P T : List (List Bool)) (Z : List ℕ),
    1≤P.length → (∀ x∈P,x.length=L) → (∀ x∈T,x.length=L) →
    unifProb (fun s : HSeed L b => ∃ z∈Z, ∃ x, z≤x ∧ x≤z+P.length ∧
      x+P.length≤T.length ∧ KeyBad (hashEval L b s) P T x) ≤
      Z.length*(2*K*Real.logb 2 (2+(P.length:ℝ)*L/b)^2/(2:ℝ)^((b:ℝ)/2)) := by
  classical
  obtain ⟨K,hpos,hK⟩:=Formal81HashProof.bit_hash_bound
  refine ⟨K,hpos,?_⟩
  intro L b hL hb P T Z hm hp ht
  apply list_union
  intro z _
  let B:=slice T z (z+2*P.length)
  let ε:=2*K*Real.logb 2 (2+(P.length:ℝ)*L/b)^2/(2:ℝ)^((b:ℝ)/2)
  have nonneg : 0≤ε := by dsimp [ε]; positivity
  by_cases fit : z+P.length≤T.length
  · have lower : P.length≤B.length := by simp [B,slice]; omega
    have upper : B.length≤2*P.length := by simp [B,slice]
    have hbnd:=(hK L b hL hb P B hm lower hp (fun x hx => ht x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))).2
    have bound : unifProb (fun s : HSeed L b => occ P B≠occ (P.map (hashEval L b s)) (B.map (hashEval L b s)))≤ε := by
      apply hbnd.trans
      have hmpos : (0:ℝ)<P.length := by exact_mod_cast hm
      have ratio : (B.length:ℝ)/P.length≤2 := (div_le_iff₀ hmpos).mpr (by exact_mod_cast upper)
      dsimp [ε]; rw [mul_comm 2 K]; gcongr
    apply le_trans _ bound
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr; apply Finset.card_le_card
    intro s hs
    obtain ⟨x,hzx,hx,hin,ne,eqn⟩:= (Finset.mem_filter.mp hs).2
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    intro heq
    let f:=hashEval L b s
    have window:=BlockCollision_in_block T z x P.length hzx hx
    change slice B (x-z) (x-z+P.length)=_ at window
    have hlen : x-z+P.length≤B.length := by simp [B,slice]; omega
    have hashed : x-z∈occ (P.map f) (B.map f) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by simp only [List.length_map]; omega),?_⟩
      change slice (B.map f) (x-z) (x-z+(P.map f).length)=P.map f
      simpa [slice] using (congrArg (List.map f) window).trans eqn
    have before : x-z∈occ P B := heq ▸ hashed
    exact ne (window.symm.trans (Finset.mem_filter.mp before).2)
  · have never (s : HSeed L b) :
        ¬∃ x, z≤x ∧ x≤z+P.length ∧ x+P.length≤T.length ∧ KeyBad (hashEval L b s) P T x := by
      rintro ⟨x,h₁,_,h₂,_⟩; omega
    simpa [unifProb,never] using nonneg

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

def keyGroups (σ m i g : ℕ) (S : List Label) := chunks (keyOf σ m i) S g

theorem group_key_sizes (σ m i g : ℕ) (S : List Label) (h : ∀ a∈S,Coded σ m i a) :
    ∀ x∈keyGroups σ m i g S,x.length=g*levelBits σ m i := by
  intro x hx; obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
  have span:=(Nat.mul_le_mul_right g (List.mem_range.mp hj)).trans (Nat.div_mul_le_self _ _)
  rw [key_width (slice S (j*g) ((j+1)*g)) (fun a ha => h a (List.mem_of_mem_drop (List.mem_of_mem_take ha)))]
  simp only [slice,List.length_take,List.length_drop,Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
  rw [Nat.min_eq_left (by change (j+1)*g≤S.length at span; rw [Nat.add_mul,one_mul] at span; omega)]

private theorem KeyWindows_aligned (S : List Label) (g a k : ℕ) :
    slice S (a*g) ((a+k+1)*g)=slice S (a*g) ((a+k)*g)++slice S ((a+k)*g) ((a+k+1)*g) :=
  (slices_append S (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))).symm

theorem decode_window (σ m i g : ℕ) (P T : List Label) (p x k : ℕ)
    (hp : p+k≤P.length/g) (ht : x+k≤T.length/g)
    (cp : ∀ a∈P,Coded σ m i a) (ct : ∀ a∈T,Coded σ m i a)
    (eqn : slice (keyGroups σ m i g P) p (p+k)=slice (keyGroups σ m i g T) x (x+k)) :
    slice P (p*g) ((p+k)*g)=slice T (x*g) ((x+k)*g) := by
  let G:=keyGroups σ m i g
  have hlen (S : List Label) (a : ℕ) (h : a+k≤S.length/g) :
      (slice (G S) a (a+k)).length=k := by simp [G,keyGroups,chunks,slice]; omega
  have cells (j : ℕ) (hj : j<k) :
      slice P ((p+j)*g) ((p+j+1)*g)=slice T ((x+j)*g) ((x+j+1)*g) := by
    have idx : j<(slice (G P) p (p+k)).length := hj.trans_eq (hlen P p hp).symm
    have he:=List.getElem_of_eq eqn idx
    simp only [G,keyGroups,chunks,slice,List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_range] at he
    have full (S : List Label) (a : ℕ) (h : a<S.length/g) :
        (slice S (a*g) ((a+1)*g)).length=g := by
      have endp:=(Nat.mul_le_mul_right g h).trans (Nat.div_mul_le_self _ _)
      simp [slice,Nat.add_mul] at endp ⊢; omega
    exact key_injective ((full P _ (by omega)).trans (full T _ (by omega)).symm)
      (fun a ha => cp a (List.mem_of_mem_drop (List.mem_of_mem_take ha)))
      (fun a ha => ct a (List.mem_of_mem_drop (List.mem_of_mem_take ha))) he
  have upto (q : ℕ) (hq : q≤k) :
      slice P (p*g) ((p+q)*g)=slice T (x*g) ((x+q)*g) := by
    induction q with
    | zero => simp [slice]
    | succ q ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc,KeyWindows_aligned,KeyWindows_aligned,ih (by omega),cells q (by omega)]
  exact upto k le_rfl

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

def Determines (skip : ℕ) (P T : List ParseTree) := ∀ p (hp : p<P.length), skip≤p →
  ∀ t (ht : t<T.length), P[p].leaves=T[t].leaves → P[p].label=T[t].label

private theorem LeafDeterminesLabel_pad_cases (S : List ParseTree) (C : List Bool) (u v : Label) (c i w j : ℕ)
    (hj : j<(paddedNodes S C i w u c v).length) :
    let H:=paddedNodes S C i w u c v
    (∃ k, ∃ hk : k<S.length, padRho (labels S) C u c v k=j ∧ H[j]=S[k]) ∨ H[j]=.padding i w := by
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  change j<H.length at hj
  by_cases hit : ∃ k<S.length, r k=j
  · obtain ⟨k,hk,e⟩:=hit
    have he:=expand_eq S r (.padding i w) (rho_strict ..) hk
    change H.getD (r k) (.padding i w)=S.getD k (.padding i w) at he
    rw [e] at he
    exact Or.inl ⟨k,hk,e,by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using he⟩
  · have he:=expand_other S r (.padding i w) j (fun k hk e => hit ⟨k,hk,e⟩)
    change H.getD j (.padding i w)=.padding i w at he
    exact Or.inr (by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using he)

private theorem LeafDeterminesLabel_raw_not_padding (t : ParseTree) (w : ℕ) (h : RawHead t.leaves) :
    t.leaves≠List.replicate w Leaf.hash := by
  obtain ⟨a,ha⟩:=h
  intro eqn; rw [eqn] at ha; cases w <;> simp [List.replicate_succ] at ha

theorem padded_determines (P T : List ParseTree) (A C : List Bool) (u v : Label) (c i w : ℕ)
    (hp : RawNodes 1 P) (ht : RawNodes 0 T) (hdet : Determines 1 P T) :
    Determines (c+2) (paddedNodes P A i w u c v) (paddedNodes T C i w u c v) := by
  intro j hj hmin k hk he
  have h0 : padRho (labels P) A u c v 0=0 := by
    unfold padRho; cases trigOcc (labels P) A u c v <;> simp [padShift]
  rcases LeafDeterminesLabel_pad_cases P A u v c i w j hj with ⟨p,hp',hr,h⟩|h
  · have hpos : 1≤p := by
      by_contra! hh
      have hz : p=0 := by omega
      rw [hz,h0] at hr; omega
    rw [h] at he ⊢
    rcases LeafDeterminesLabel_pad_cases T C u v c i w k hk with ⟨t,ht',_,h'⟩|h'
    · rw [h'] at he ⊢; exact hdet p hp' hpos t ht' he
    · rw [h'] at he; exact False.elim (LeafDeterminesLabel_raw_not_padding _ w (hp p hp' hpos) he)
  · rw [h] at he ⊢
    rcases LeafDeterminesLabel_pad_cases T C u v c i w k hk with ⟨t,ht',_,h'⟩|h'
    · rw [h'] at he; exact False.elim (LeafDeterminesLabel_raw_not_padding _ w (ht t ht' (Nat.zero_le _)) he.symm)
    · rw [h']

theorem leaf_cell (S : List ParseTree) (w j : ℕ) (hj : j<S.length)
    (hw : ∀ t∈S, t.leaves.length=w) :
    slice (leavesOf S) (j*w) ((j+1)*w)=S[j].leaves := by
  have hd:=(flat_take_drop ParseTree.leaves S w j hw).2
  unfold slice leavesOf
  rw [hd,Nat.add_mul,one_mul,Nat.add_sub_cancel_left,←List.getElem_cons_drop hj,List.flatMap_cons,
    ←hw S[j] (List.getElem_mem hj),List.take_left]

theorem parent_at (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w j : ℕ) (hne : u≠v)
    (hj : j<(padGroup F i w u c v S C).2.2.2.2.1.length) :
    let G:=padGroup F i w u c v S C
    let g:=c+2
    let H:=paddedNodes S C i w u c v
    let groupNodes:=slice H (j*g) ((j+1)*g)
    G.2.2.2.2.1[j].leaves=leavesOf groupNodes ∧
      G.2.2.2.2.1[j].label=
        (let r:=F i u v c (labels groupNodes); Label.node r.1 r.2.1 r.2.2) := by
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let g:=c+2
  let f:=parentNode F i u v c
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  let zs:=slice Z (j*g) ((j+1)*g)
  have hm : zs.map Prod.snd=slice H (j*g) ((j+1)*g) := by simp [zs,slice,←hz]
  have hb : (chunks f Z g)[j]=f zs := by simp [chunks,zs]
  dsimp only
  change (chunks f Z g)[j].leaves=_ ∧ (chunks f Z g)[j].label=_
  rw [hb]
  constructor
  · exact (parent_leaves F i u v c zs).trans (congrArg leavesOf hm)
  · have hl : zs.map (fun x => x.2.label)=labels (slice H (j*g) ((j+1)*g)) := by
      rw [←hm]; simp [labels,List.map_map,Function.comp_def]
    exact congrArg (fun xs => let out:=F i u v c xs; Label.node out.1 out.2.1 out.2.2) hl

theorem parent_determines (F : GroupHash) (P T : List ParseTree) (A C : List Bool) (u v : Label)
    (c i w : ℕ) (hne : u≠v) (hpw : ∀ t∈P,t.leaves.length=w) (htw : ∀ t∈T,t.leaves.length=w)
    (hd : Determines (c+2) (paddedNodes P A i w u c v) (paddedNodes T C i w u c v)) :
    Determines 1 (padGroup F i w u c v P A).2.2.2.2.1 (padGroup F i w u c v T C).2.2.2.2.1 := by
  intro p hp hpos t ht he
  let g:=c+2
  let H:=paddedNodes P A i w u c v
  let V:=paddedNodes T C i w u c v
  let G:=slice H (p*g) ((p+1)*g)
  let W:=slice V (t*g) ((t+1)*g)
  obtain ⟨pleaf,pl⟩:=parent_at F P A u v c i w p hne hp
  obtain ⟨tleaf,tl⟩:=parent_at F T C u v c i w t hne ht
  have hleave : leavesOf G=leavesOf W := pleaf.symm.trans (he.trans tleaf)
  have width (S : List ParseTree) (D : List Bool) (j : ℕ) (hj : j<(padGroup F i w u c v S D).2.2.2.2.1.length) :
      (slice (paddedNodes S D i w u c v) (j*g) ((j+1)*g)).length=g := by
    let Z:=payload S D i w u c v
    change j<(chunks _ Z g).length at hj
    simp only [chunks,List.length_map,List.length_range] at hj
    have hbound := (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self Z.length g)
    have hlen:= (payload_spec S D i w u c v hne).2.1
    change Z.length=_ at hlen
    change (j+1)*g≤Z.length at hbound
    rw [Nat.add_mul,one_mul,hlen] at hbound
    simp [slice,Nat.add_mul]; omega
  have hG : G.length=g := width P A p hp
  have hW : W.length=g := width T C t ht
  have hlabel : labels G=labels W := by
    apply List.ext_getElem (by simp [labels,hG,hW])
    intro k hk hk'
    have hkg : k<G.length := by simpa [labels] using hk
    have hkw : k<W.length := by simpa [labels] using hk'
    have hwH := expanded_width P (padRho (labels P) A u c v) i w hpw
    have hwV := expanded_width T (padRho (labels T) C u c v) i w htw
    have a:=leaf_cell G w k hkg (fun x hx => hwH x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    have b:=leaf_cell W w k hkw (fun x hx => hwV x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    rw [hleave,b] at a
    have eh : G[k].leaves=W[k].leaves := a.symm
    simp only [G,W,slice,List.getElem_take,List.getElem_drop] at eh
    have hc:= hd (p*g+k) _ (by have := Nat.mul_le_mul_right g hpos; dsimp [g] at *; omega)
      (t*g+k) _ eh
    simpa [labels,G,W,slice] using hc
  rw [pl,tl]; change Label.node _ _ _ = Label.node _ _ _
  change (let r:=F i u v c (labels G); Label.node r.1 r.2.1 r.2.2) =
    (let r:=F i u v c (labels W); Label.node r.1 r.2.1 r.2.2)
  rw [hlabel]

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof Formal81ResidualProof

def hashPart : Label→List Bool
  | .node y _ _ => y
  | _ => []

private theorem GroupHashView_hash_view {σ m : ℕ} (ω : Seeds σ m) (i w : ℕ) (u v : Label) (c : ℕ)
    (S : List ParseTree) (A : List Bool) (hne : u≠v) (hz : Label.marker i∉labels S) :
    let G:=padGroup (seededF ω) i w u c v S A
    let l:=(c+2)*levelBits σ m i
    (labels G.2.2.2.2.1).map hashPart=(keyGroups σ m i (c+2) G.1).map (hashEval l (hashB σ m) (levelSeed ω i l)) := by
  let H:=paddedNodes S A i w u c v
  let G:=padGroup (seededF ω) i w u c v S A
  let g:=c+2
  let W:=(pad (labels S) A u c v (.marker i)).1
  have padEq : labels H=W := padded_labels S A u v c i w hne hz
  have hlen : G.2.2.2.2.1.length = W.length/g := by
    change (chunks _ (payload S A i w u c v) g).length=_
    have eqp:=(payload_spec S A i w u c v hne).2.1
    change (payload S A i w u c v).length=H.length at eqp
    rw [←padEq]; simp [chunks,eqp,labels]
  dsimp only
  apply List.ext_getElem
  · simp only [List.length_map,labels,keyGroups,chunks,List.length_range]; exact hlen
  · intro j hj _
    have hj' : j<G.2.2.2.2.1.length := by simpa only [labels,List.length_map] using hj
    have pl:=(parent_at (seededF ω) S A u v c i w j hne hj').2
    simp only [labels,List.getElem_map,keyGroups,chunks,List.getElem_range]
    rw [pl]
    change hashEval _ _ _ (keyOf σ m i (labels (slice H (j*g) ((j+1)*g))))=
      hashEval _ _ _ (keyOf σ m i (slice W (j*g) ((j+1)*g)))
    rw [←padEq]; simp [labels,slice]

theorem both_hash_views {σ m : ℕ} (ω : Seeds σ m) (L D : Level) (h : Adjacent (seededF ω) L D)
    (shape : BothShapes L) :
    let l:=L.g*levelBits σ m L.i
    let f:=hashEval l (hashB σ m) (levelSeed ω L.i l)
    (labels D.P).map hashPart=(keyGroups σ m L.i L.g L.hatP).map f ∧
    (labels D.T).map hashPart=(keyGroups σ m L.i L.g L.hatT).map f := by
  constructor
  · rw [h.next.pat,h.ppadding]; exact GroupHashView_hash_view ω _ _ _ _ _ _ _ h.distinct (shape.1.noMarkers _)
  · rw [h.next.txt,h.tpadding]; exact GroupHashView_hash_view ω _ _ _ _ _ _ _ h.distinct (shape.2.noMarkers _)

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

def patKeys (σ m : ℕ) (L : Level) := (keyGroups σ m L.i L.g L.hatP).drop 1
def textKeys (σ m : ℕ) (L : Level) := keyGroups σ m L.i L.g L.hatT

theorem padded_coded {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤P.length)
    (j : ℕ) (hj : j<topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) j
    (∀ a∈L.hatP,Coded σ P.length L.i a) ∧ ∀ a∈L.hatT,Coded σ P.length L.i a := by
  let L:=lvl (seededBuild P T ω) j
  have adj : Adjacent (seededF ω) L _:=adjacent (seededF ω) (rawStr P) (rawStr T) j hj
  have shape:=reachable_shape (seededF ω) (rawStr P) (rawStr T) j hj.le
  have ind : L.i=j := (dimensions _ (rawStr P) (rawStr T) j hj.le).1
  obtain ⟨hp,ht⟩:=levels_coded P T ω hm j hj.le
  have aux (S : List ParseTree) (A : List Bool) (hz : Label.marker L.i∉labels S)
      (h : ∀ z∈S,Coded σ P.length j z.label) :
      ∀ a∈(pad (labels S) A L.u L.c L.v (.marker L.i)).1,Coded σ P.length L.i a := by
    rw [←padded_labels S A L.u L.v L.c L.i L.w adj.distinct hz]
    intro a ha; obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
    exact expand_coded σ P.length L.i L.w S _ (ind ▸ h) v hv
  change (∀ a∈L.hatP,_) ∧ ∀ a∈L.hatT,_
  rw [adj.ppadding,adj.tpadding]
  exact ⟨aux _ _ (shape.1.noMarkers _) hp,aux _ _ (shape.2.noMarkers _) ht⟩

theorem keys_lengths {σ m : ℕ} (ω : Seeds σ m) (L D : Level) (a : Adjacent (seededF ω) L D)
    (shape : BothShapes L) : (patKeys σ m L).length=D.mi ∧ (textKeys σ m L).length=D.T.length := by
  obtain ⟨hp,ht⟩:=both_hash_views ω L D a shape
  have p:=congrArg List.length hp
  have t:=congrArg List.length ht
  simp only [labels,List.length_map] at p t
  exact ⟨by simp only [patKeys,List.length_drop,Level.mi,p],t.symm⟩

theorem failure_key {σ m : ℕ} (ω : Seeds σ m) (L D : Level) (a : Adjacent (seededF ω) L D)
    (shape : BothShapes L) (cp : ∀ l∈L.hatP,Coded σ m L.i l) (ct : ∀ l∈L.hatT,Coded σ m L.i l)
    (x : ℕ) (hx : x≤D.T.length) (fail : ¬Implication20 L D x) :
    let l:=L.g*levelBits σ m L.i
    let P:=patKeys σ m L
    let T:=textKeys σ m L
    1≤P.length ∧ x+P.length≤T.length ∧ KeyBad (hashEval l (hashB σ m) (levelSeed ω L.i l)) P T x := by
  classical
  let l:=L.g*levelBits σ m L.i
  let f:=hashEval l (hashB σ m) (levelSeed ω L.i l)
  let A:=keyGroups σ m L.i L.g L.hatP
  let P:=patKeys σ m L
  let T:=textKeys σ m L
  have sizes:=keys_lengths ω L D a shape
  have ps : P.length=D.mi:=sizes.1
  have ts : T.length=D.T.length:=sizes.2
  obtain ⟨hp,ht⟩:=both_hash_views ω L D a shape
  have alen : A.length=D.P.length := by simpa only [labels,List.length_map] using (congrArg List.length hp).symm
  have e : D.labelsAgree x ∧ ¬slice L.hatT (x*L.g) ((x+D.mi)*L.g)=slice L.hatP L.g (D.P.length*L.g) :=
    Classical.not_imp.mp fail
  have nonempty : 1≤D.mi := by
    by_contra! no
    have z : D.mi=0 := by omega
    apply e.2
    have small : D.P.length≤1 := by unfold Level.mi at no; omega
    have mul:=Nat.mul_le_mul_right L.g small
    simp [z,slice,Nat.sub_eq_zero_of_le (show D.P.length*L.g≤L.g by simpa using mul)]
  have one : 1+D.mi=D.P.length := by unfold Level.mi at *; omega
  have hfit : x+D.mi≤D.T.length := by
    have h:=congrArg List.length e.1
    change (slice (labels D.T) x (x+D.mi)).length=(slice (labels D.P) 1 (D.mi+1)).length at h
    simp [slice,labels,Level.mi] at h; unfold Level.mi; omega
  have ap : slice A 1 (1+D.mi)=P := by
    change ((A.drop 1).take _)=A.drop 1
    rw [Nat.add_sub_cancel_left]; apply List.take_of_length_le
    simp [alen,Level.mi]
  refine ⟨ps.symm ▸ nonempty,by rwa [ps,ts],?_,?_⟩
  · intro eqn
    apply e.2
    have wp : 1+D.mi≤L.hatP.length/L.g := by rw [one,←alen]; simp [A,keyGroups,chunks]
    have wt : x+D.mi≤L.hatT.length/L.g := by simpa [←ts,T,textKeys,keyGroups,chunks] using hfit
    have h:=decode_window σ m L.i L.g L.hatP L.hatT 1 x D.mi wp wt cp ct (ap.trans (ps ▸ eqn.symm))
    simpa [one] using h.symm
  · have h:=congrArg (List.map hashPart) e.1
    change (slice (labels D.T) x (x+D.mi)).map hashPart=(slice (labels D.P) 1 (D.mi+1)).map hashPart at h
    have mapSlice {α β : Type} (f : α→β) (S : List α) (a b : ℕ) :
        (slice S a b).map f=slice (S.map f) a b := by simp [slice]
    rw [mapSlice,mapSlice,ht,hp,←mapSlice,←mapSlice,Nat.add_comm D.mi 1,ap] at h
    change (slice T x (x+P.length)).map f=P.map f
    rw [ps]; exact h

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

def Selected (B : List Level) (i : ℕ) (τ : ℝ) (x : ℕ) :=
  let D:=lvl B (i+1)
  x∈D.Ai ∩ D.Wi τ ∨ ((∃ j  <  i+1, (lvl B j).IsHeavy τ) ∧ x∈D.Ai)

def BadAt {σ : ℕ} (P T : List (Fin σ)) (τ : ℝ) (i : ℕ) (ω : Seeds σ P.length) :=
  let B:=seededBuild P T ω
  i < topIndex B ∧ ∃ x, Selected B i τ x ∧ ¬Implication20 (lvl B i) (lvl B (i+1)) x

theorem replace_expose {σ m : ℕ} (P T : List ℕ) (ω : Seeds σ m) (a : Fin (m+2)) (s : SeedBlock σ m)
    (j : ℕ) (hj : j ≤ a.val) :
    let B:=build (seededF ω) P T
    let C:=build (seededF (Function.update ω a s)) P T
    lvl B j=lvl C j ∧ (j < topIndex B ↔ j < topIndex C) := by
  apply expose_seed
  intro b hb
  rw [Function.update_of_ne (show b≠a by intro h; subst b; omega)]

theorem frozen_window {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1 ≤ P.length) (hmn : P.length ≤ T.length) (hn : T.length ≤ 2*P.length)
    (a : Fin (P.length+2)) (hi : a.val < topIndex (seededBuild P T ω)) :
    let i:=a.val
    let L:=lvl (seededBuild P T ω) i
    let W:=patKeys σ P.length L
    let V:=textKeys σ P.length L
    let τ:=(P.length:ℝ)/(4*bigL σ P.length)
    let l:=L.g*levelBits σ P.length L.i
    ∃ Z : List ℕ, Z.length ≤ 8*bigL σ P.length ∧ ∀ s : SeedBlock σ P.length,
      BadAt P T τ i (Function.update ω a s) →
      ∃ z∈Z, ∃ x, z ≤ x ∧ x ≤ z+W.length ∧ x+W.length ≤ V.length ∧
        KeyBad (hashEval l (hashB σ P.length) (levelSeed (Function.update ω a s) i l)) W V x := by
  let B:=seededBuild P T ω
  let i:=a.val
  let L:=lvl B i
  let D:=lvl B (i+1)
  let τ:=(P.length:ℝ)/(4*bigL σ P.length)
  obtain ⟨Z,hz,cover⟩:=level_cover P T ω hm hmn hn (i+1) hi
  have adj : Adjacent (seededF ω) L D := adjacent _ _ _ i hi
  have shape : BothShapes L :=reachable_shape _ _ _ i hi.le
  have sizes:=keys_lengths ω L D adj shape
  have ind : L.i=i := (dimensions _ (rawStr P) (rawStr T) i hi.le).1
  obtain ⟨cp,ct⟩:=padded_coded P T ω hm i hi
  refine ⟨Z,hz,?_⟩
  intro s bad
  let ξ:=Function.update ω a s
  let C:=seededBuild P T ξ
  let U:=lvl C (i+1)
  obtain ⟨hc,x,sel,fail⟩:=bad
  change i < topIndex C at hc
  have eqn (j : ℕ) (hj : j ≤ i) : lvl B j=lvl C j :=
    (replace_expose (rawStr P) (rawStr T) ω a s j hj).1
  have old : L=lvl C i :=eqn i le_rfl
  have adj' : Adjacent (seededF ξ) L U := old ▸ (adjacent _ _ _ i hc)
  obtain ⟨mi,_,ae,we⟩:=next_exposure adj adj' τ
  change x∈U.Ai ∩ U.Wi τ ∨ ((∃ j  <  i+1,(lvl C j).IsHeavy τ) ∧ x∈U.Ai) at sel
  have hit : Selected B i τ x := by
    change x∈D.Ai ∩ D.Wi τ ∨ ((∃ j  <  i+1,(lvl B j).IsHeavy τ) ∧ x∈D.Ai)
    rw [ae,we]; apply sel.imp id
    rintro ⟨⟨j,hj,h⟩,ha⟩
    exact ⟨⟨j,hj,(eqn j (by omega)) ▸ h⟩,ha⟩
  obtain ⟨z,mem,left,right⟩:=cover x hit
  change ¬Implication20 (lvl C i) U x at fail
  rw [←old] at fail
  have active : x∈U.Ai :=sel.elim (fun h => h.1) (fun h => h.2)
  obtain ⟨_,fit,key⟩:=failure_key ξ L U adj' shape cp ct x active.1 fail
  refine ⟨z,mem,x,left,?_,fit,?_⟩
  · change x ≤ z+(patKeys σ P.length L).length; rw [sizes.1]; exact right
  · change KeyBad (hashEval _ _ (levelSeed ξ i _)) _ _ _
    simpa only [ind] using key

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream

theorem local_parameters {σ m : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ σ) :
    0 < hashB σ m ∧ ∀ i,0 < levelBits σ m i := by
  have h₁ : 0 < Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
  have h₂ : 1 < bigL σ m := by unfold bigL; omega
  constructor
  · have h:=Nat.clog_pos (by decide : 1 < 2) h₂; unfold hashB; omega
  · intro i; unfold levelBits; split
    · exact Nat.clog_pos (by decide) (by omega)
    · omega

theorem level_log {σ m g M : ℕ} (i : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ σ) (hg : g ≤ m+1) (hM : M ≤ m+1) :
    Real.logb 2 (2+(M:ℝ)*(g*levelBits σ m i:ℕ)/hashB σ m) ≤ 2*bigL σ m := by
  let q:=Nat.clog 2 (m+σ)
  let t:=2^q
  have bound (a : ℕ) : Nat.clog 2 a ≤ a := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have cap : m+σ ≤ t := Nat.le_pow_clog (by decide) _
  have hq : 1 ≤ q := Nat.clog_pos (by decide) (by omega)
  have qt : q ≤ t := (bound _).trans cap
  have hbits : levelBits σ m i ≤ 174*t := by
    have a:=bound (σ+2)
    have b:=bound (bigL σ m)
    have c:=bound (4*bigL σ m)
    have d:=bound (bigL σ m+1)
    unfold levelBits; split <;> dsimp [hashB,bCnt,kCnt,expBits,bigL,q] at * <;> omega
  have tpos : 1 ≤ t := Nat.one_le_pow _ _ (by decide)
  have val : M*(g*levelBits σ m i) ≤ t*(t*(174*t)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hbits)
  have maxpow : 2+M*(g*levelBits σ m i) ≤ 2^(8+3*q) := by
    rw [pow_add, Nat.mul_comm 3 q,pow_mul]
    change 2+M*(g*levelBits σ m i) ≤ 256*t^3
    have ht : 1 ≤ t^3 := Nat.one_le_pow _ _ tpos
    nlinarith only [val,ht]
  have hfinal := maxpow.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 8+3*q ≤ 2*bigL σ m by change _ ≤ 2*(8*q); omega))
  let x:=(M:ℝ)*(g*levelBits σ m i:ℕ)
  have hden : (1:ℝ) ≤ hashB σ m := by exact_mod_cast (local_parameters hm hs).1
  have he : 2+x/hashB σ m ≤ (2:ℝ)^(2*bigL σ m) :=
    (add_le_add_right (div_le_self (by dsimp [x]; positivity) hden) 2).trans (by dsimp [x]; exact_mod_cast hfinal)
  have log:=Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by dsimp [x]; positivity) he
  simpa only [x,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one,Nat.cast_mul,Nat.cast_ofNat] using log

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream Formal81CompletenessProof

private theorem PerLevelProbability_prob_mono' {S : Type*} [Fintype S] {E U : S→Prop} (h : ∀ s,E s→U s) : unifProb E ≤ unifProb U := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun s _ => h s))

theorem per_level : ∃ K : ℝ, 0 ≤ K ∧ ∀ {σ : ℕ} (P T : List (Fin σ)) (hm : 1 ≤ P.length)
    (hmn : P.length ≤ T.length) (hn : T.length ≤ 2*P.length) (i : ℕ),
    let τ:=(P.length:ℝ)/(4*bigL σ P.length)
    unifProb (BadAt P T τ i) ≤ K*(bigL σ P.length:ℝ)^3/(2:ℝ)^((hashB σ P.length:ℝ)/2) := by
  classical
  obtain ⟨K,hK,bounds⟩:=hash_block_cover
  refine ⟨64*K,by positivity,?_⟩
  intro σ P T hm hmn hn i
  let m:=P.length
  let b:=hashB σ m
  let H:=bigL σ m
  let τ:=(m:ℝ)/(4*H)
  let den:=(2:ℝ)^((b:ℝ)/2)
  let ε:=64*K*(H:ℝ)^3/den
  change unifProb (BadAt P T τ i) ≤ ε
  have hz : 0 ≤ ε := by dsimp [ε,den]; positivity
  by_cases safe : i  <  m+2
  case neg =>
    have no (ω : Seeds σ m) : ¬BadAt P T τ i ω := by
      intro bad
      have hd:=(dimensions (seededF ω) (rawStr P) (rawStr T) 0 (Nat.zero_le _)).2.1
      have : topIndex (seededBuild P T ω) ≤ m+2 := by simpa [rawStr,seededBuild,m] using hd
      exact safe (bad.1.trans_le this)
    simpa [unifProb,no] using hz
  let a : Fin (m+2):=⟨i,safe⟩
  apply fresh_block a
  intro ω
  let B:=seededBuild P T ω
  by_cases alive : i < topIndex B
  case neg =>
    have no (s : SeedBlock σ m) : ¬BadAt P T τ i (Function.update ω a s) := by
      intro bad
      exact alive ((replace_expose (rawStr P) (rawStr T) ω a s i le_rfl).2.mpr bad.1)
    simpa [unifProb,no] using hz
  let L:=lvl B i
  let D:=lvl B (i+1)
  let W:=patKeys σ m L
  let V:=textKeys σ m L
  let l:=L.g*levelBits σ m L.i
  obtain ⟨Z,hzlen,cover⟩:=frozen_window P T ω hm hmn hn a alive
  let E (s : HSeed l b) := ∃ z∈Z, ∃ x, z ≤ x ∧ x ≤ z+W.length ∧ x+W.length ≤ V.length ∧ KeyBad (hashEval l b s) W V x
  have ind : L.i=i := (dimensions _ (rawStr P) (rawStr T) i alive.le).1
  have fits : hashRounds l b ≤ blockLen σ m :=(seed_fits P T ω alive).2
  have transfer:=PerLevelProbability_prob_mono' (E:=fun s : SeedBlock σ m => BadAt P T τ i (Function.update ω a s))
    (U:=fun s => E (levelSeed (Function.update ω a s) a.val l)) cover
  rw [level_seed_law ω a fits E] at transfer
  apply transfer.trans
  by_cases empty : W=[]
  case pos =>
    have no (s : HSeed l b) : ¬E s := by
      rintro ⟨_,_,x,_,_,_,he,_⟩; simp [empty,slice] at he
    simpa [unifProb,no] using hz
  have hM:=List.length_pos_iff.mpr empty
  have hs : 1 ≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hbp:=local_parameters (m:=m) hm hs
  have lg : 0 < l := Nat.mul_pos (by unfold Level.g; omega) (hbp.2 _)
  obtain ⟨pc,tc⟩:=padded_coded P T ω hm i alive
  have bound:=bounds l b lg hbp.1 W V Z hM
    (fun x hx => group_key_sizes σ m L.i L.g L.hatP pc x (List.mem_of_mem_drop hx))
    (group_key_sizes σ m L.i L.g L.hatT tc)
  have adj : Adjacent (seededF ω) L D:=adjacent _ _ _ i alive
  have dimL:=dimensions (seededF ω) (rawStr P) (rawStr T) i alive.le
  have dimD:=dimensions (seededF ω) (rawStr P) (rawStr T) (i+1) alive
  have hg : L.g ≤ m+1 := by simpa [rawStr,m] using adj.span.trans dimL.2.2
  have sz : W.length=D.mi := (keys_lengths ω L D adj (reachable_shape _ _ _ i alive.le)).1
  have hsize : W.length ≤ m+1 := by
    rw [sz]; apply (Nat.sub_le _ _).trans; simpa [D,B,seededBuild,rawStr,m] using dimD.2.2
  have log:=level_log L.i hm hs hg hsize
  let x:=Real.logb 2 (2+(W.length:ℝ)*l/b)
  have hx0 : (0:ℝ)≤(W.length:ℝ)*l/b := by positivity
  have nonneg : 0≤x := Real.logb_nonneg (by norm_num) (show (1:ℝ)≤2+(W.length:ℝ)*l/b by linarith)
  have xl : x ≤ 2*H := by exact log
  have zl : (Z.length:ℝ) ≤ 8*H := by exact_mod_cast hzlen
  apply bound.trans
  change (Z.length:ℝ)*(2*K*x^2/den) ≤ ε
  calc
    _  ≤  (8*(H:ℝ))*(2*K*(2*(H:ℝ))^2/den) := by gcongr
    _ = ε := by dsimp [ε]; ring

end ExactPatternStream.Formal81SoundProof

namespace ExactPatternStream.Formal81MainProof
theorem uniform_complement {S : Type*} [Fintype S] [Nonempty S] (E : S → Prop) :
    unifProb E + unifProb (fun s => ¬E s) = 1 := by
  classical
  unfold unifProb
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, div_self]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S).ne'


end ExactPatternStream.Formal81MainProof

namespace ExactPatternStream.Formal81SoundProof
open ExactPatternStream

def LocalEvent (B : List Level) (τ : ℝ) := ∀ r : ℕ, 1≤r → r≤topIndex B →
  (∀ x∈(lvl B r).Ai ∩ (lvl B r).Wi τ, Implication20 (lvl B (r-1)) (lvl B r) x) ∧
    ((∃ j<r, (lvl B j).IsHeavy τ) → ∀ x∈(lvl B r).Ai, Implication20 (lvl B (r-1)) (lvl B r) x)

def LocalBound : Prop := ∃ K : ℝ, ∀ (σ : ℕ) (P T : List (Fin σ)), 1≤P.length →
  P.length≤T.length → T.length≤2*P.length →
  1-K*(bigL σ P.length:ℝ)^4/(2:ℝ)^((hashB σ P.length:ℝ)/2) ≤
    unifProb (fun ω : Seeds σ P.length =>
      LocalEvent (seededBuild P T ω) ((P.length:ℝ)/(4*bigL σ P.length)))

theorem local_soundness : LocalBound := by
  classical
  obtain ⟨K,_,hK⟩:=per_level
  refine ⟨K,?_⟩
  intro σ P T hm hmn hn
  let H:=bigL σ P.length
  let τ:=(P.length:ℝ)/(4*H)
  let ε:=K*(H:ℝ)^3/(2:ℝ)^((hashB σ P.length:ℝ)/2)
  let E (ω : Seeds σ P.length):=LocalEvent (seededBuild P T ω) τ
  have union:=list_union (List.range H) (BadAt P T τ) ε (fun i _ => hK P T hm hmn hn i)
  have bad (ω : Seeds σ P.length) (h : ¬E ω) : ∃ i∈List.range H,BadAt P T τ i ω := by
    by_contra! none
    apply h
    intro r hr top
    let i:=r-1
    have eqn : i+1=r := by dsimp [i]; omega
    have hH:=depth_budget P T ω hm r top
    have inside : i∈List.range H := List.mem_range.mpr (by change i < H; change r ≤ H at hH; omega)
    have good (x : ℕ) (hx : Selected (seededBuild P T ω) i τ x) :
        Implication20 (lvl (seededBuild P T ω) (r-1)) (lvl (seededBuild P T ω) r) x := by
      by_contra fail
      apply none i inside
      exact ⟨by omega,x,hx,by simpa only [eqn] using fail⟩
    constructor
    · intro x hx; exact good x (by unfold Selected; rw [eqn]; exact Or.inl hx)
    · intro hist x hx; exact good x (by unfold Selected; rw [eqn]; exact Or.inr ⟨hist,hx⟩)
  have cover : unifProb (fun ω => ¬E ω)≤unifProb (fun ω => ∃ i∈List.range H,BadAt P T τ i ω) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr; apply Finset.card_le_card
    intro s hs
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hs ⊢
    exact bad s hs
  have both:=Formal81MainProof.uniform_complement E
  have bound:=cover.trans union
  rw [List.length_range] at bound
  have alg : (H:ℝ)*ε=K*(H:ℝ)^4/(2:ℝ)^((hashB σ P.length:ℝ)/2) := by dsimp [ε]; ring
  rw [alg] at bound
  change 1-_≤unifProb E
  linarith

end ExactPatternStream.Formal81SoundProof

open ExactPatternStream

theorem solution : ∃ K : ℝ, ∀ (σ : ℕ) (P T : List (Fin σ)), 1 ≤ P.length → P.length ≤ T.length →
    T.length ≤ 2 * P.length →
    let τ : ℝ := (P.length : ℝ) / (4 * (bigL σ P.length : ℝ))
    1 - K * (bigL σ P.length : ℝ) ^ 4 / (2 : ℝ) ^ ((hashB σ P.length : ℝ) / 2) ≤
      unifProb (fun ω : Seeds σ P.length =>
        let B := seededBuild P T ω
        ∀ r : ℕ, 1 ≤ r → r ≤ topIndex B →
          (∀ x ∈ (lvl B r).Ai ∩ (lvl B r).Wi τ, Implication20 (lvl B (r - 1)) (lvl B r) x) ∧
          ((∃ j < r, (lvl B j).IsHeavy τ) →
            ∀ x ∈ (lvl B r).Ai, Implication20 (lvl B (r - 1)) (lvl B r) x)) := Formal81SoundProof.local_soundness
