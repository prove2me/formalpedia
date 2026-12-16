-- Prove2me | solution 1 for P04ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:01:24.502772+00:00
-- url     : https://prove2.me/submissions/6fd66a13-ee07-46d5-aecd-7ecd1cff6c40

import Definitions.hex_af.hex_36.Def_P04AResult
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace IntervalKeys
open Finset
set_option maxHeartbeats 600000
variable {B : Bank} {D k n l r m : ℕ}
private def hull (p q : Key) : Key := (min p.1 q.1,max p.2 q.2)
private def step (B : Bank) (p : Key) : Finset Key :=
  insert p ((B (p.1-1) ∪ B p.2).image (hull p))
private def reachable (B : Bank) : ℕ → Key → Finset Key
  | 0,p => {p}
  | k+1,p => (step B p).biUnion (reachable B k)

private theorem number (hD : Load B D) (k : ℕ) (p : Key) :
    (reachable B k p).card ≤ (2*D+1)^k := by
  induction k generalizing p with
  | zero => simp [reachable]
  | succ k ih =>
    have bound : (step B p).card ≤ 2*D+1 := by
      refine (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
      rw [two_mul];exact (card_union_le ..).trans (Nat.add_le_add (hD _) (hD _))
    rw [reachable,pow_succ']
    refine card_biUnion_le.trans ((sum_le_sum (fun q _ => ih q)).trans ?_)
    simpa using Nat.mul_le_mul_right ((2*D+1)^k) bound

private theorem grow (k : ℕ) (p : Key) (A : Finset Key) (s : A.card ≤ k)
    (pos : p.1 < p.2) (low : l ≤ p.1) (high : p.2 ≤ r)
    (legal : ∀ t ∈ A, l ≤ t.1 ∧ t.2 ≤ r ∧ Present B t.1 t.2)
    (covers : ∀ x, l ≤ x → x < r → (x < p.1 ∨ p.2 ≤ x) → ∃ u ∈ A, u.1 ≤ x ∧ x < u.2) :
    (l,r) ∈ reachable B k p := by
  induction k generalizing p A with
  | zero =>
    have none : A = ∅ := card_eq_zero.mp (by omega)
    have n (x) (hx : l≤x) (u : x<r) (v : x<p.1 ∨ p.2≤x) : False := by
      obtain ⟨y,hy,_⟩ := covers x hx u v;simp [none] at hy
    have L : l=p.1 := by by_contra h;exact n l le_rfl (by omega) (by omega)
    have R : r=p.2 := by by_contra h;exact n p.2 (by omega) (by omega) (by omega)
    simp [reachable,L,R]
  | succ k ih =>
    rw [reachable,mem_biUnion]
    by_cases done : l=p.1 ∧ r=p.2
    · refine ⟨p,mem_insert_self ..,ih p ∅ (by simp) pos low high (by simp) ?_⟩
      intro x xl xr h;omega
    have e : ∃ x, (x=p.1-1 ∨ x=p.2) ∧ l≤x ∧ x<r ∧ (x<p.1 ∨ p.2≤x) := by
      by_cases a : l<p.1
      · exact ⟨p.1-1,by omega⟩
      · exact ⟨p.2,by omega⟩
    obtain ⟨x,hx,lx,xr,missing⟩ := e
    obtain ⟨u,hu,ux,xu⟩ := covers x lx xr missing
    obtain ⟨ll,rr,ok⟩ := legal u hu
    have inB : u ∈ B (p.1-1) ∪ B p.2 := by
      have b : u ∈ B x := ok x ux xu
      rw [mem_union];rcases hx with rfl|rfl;exact Or.inl b;exact Or.inr b
    refine ⟨hull p u,mem_insert_of_mem (mem_image_of_mem _ inB),?_⟩
    have small := card_erase_lt_of_mem hu
    apply ih (hull p u) (A.erase u) (by omega) (by simp [hull];omega) (by simp [hull];omega)
      (by simp [hull];omega) (fun _ h => legal _ (mem_erase.mp h).2)
    intro y ly yr hole
    simp only [hull] at hole
    obtain ⟨v,hv,vy,yv⟩ := covers y ly yr (by omega)
    refine ⟨v,mem_erase.mpr ⟨?_,hv⟩,vy,yv⟩
    rintro rfl;omega

private theorem lower (B : Bank) (k n D : ℕ) (hn : 0<n) (hD : Load B D) (hb : Covers B k n) :
    n^2 ≤ 4*(3*D)^k := by
  let d := (n+1)/2
  have d0 : 0<d := by unfold d;omega
  have dn : 2*d-1 ≤ n := by unfold d;omega
  have nd : n≤2*d := by unfold d;omega
  have one : 1 ≤ D := by
    obtain ⟨A,_,e,c⟩ := hb 0 1 (by decide) hn
    obtain ⟨p,hp,lo,hi⟩ := c 0 le_rfl (by decide)
    exact (card_pos.mpr ⟨_,(e p hp).2.2 0 lo hi⟩).trans_le (hD 0)
  let T := range d ×ˢ range d
  let g := fun p : Key => (p.1,p.2+d)
  have inj : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,x⟩ h;simp [g] at h; simp [h.1,h.2]
  have sub : T.image g ⊆ reachable B k (d-1,d) := by
    intro t ht;obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp ht
    simp [T] at h
    obtain ⟨A,s,u,v⟩ := hb i (j+d) (by omega) (by omega)
    exact grow k (d-1,d) A s (by simp;omega) (by simp [g];omega) (by simp [g]) u (fun x a b _ => v x a b)
  have bound := (card_le_card sub).trans ((number hD k _).trans (Nat.pow_le_pow_left (by omega : 2*D+1≤3*D) k))
  rw [card_image_of_injective _ inj] at bound
  simp [T] at bound
  nlinarith

private theorem one (h : Present B l r) : Uses B 1 l r := by
  exact ⟨{(l,r)},by simp,by simpa using h,fun x xl xr => ⟨(l,r),by simp,xl,xr⟩⟩

private theorem join {i j : ℕ} (l0 : l≤m) (r0 : m≤r) (u : Uses B i l m) (v : Uses B j m r) :
    Uses B (i+j) l r := by
  obtain ⟨A,a,e,f⟩ := u;obtain ⟨C,c,g,h⟩ := v
  refine ⟨A∪C,(card_union_le ..).trans (Nat.add_le_add a c),?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with y|y
    · exact ⟨(e _ y).1,(e _ y).2.1.trans r0,(e _ y).2.2⟩
    · exact ⟨l0.trans (g _ y).1,(g _ y).2⟩
  · intro x xl xr
    rcases lt_or_ge x m with w|w
    · obtain ⟨p,hp,s⟩ := f x xl w;exact ⟨p,mem_union_left _ hp,s⟩
    · obtain ⟨p,hp,s⟩ := h x w xr;exact ⟨p,mem_union_right _ hp,s⟩

private theorem relax {A : Bank} {j : ℕ} (h : Uses A k l r) (kj : k≤j)
    (b : ∀ x, l≤x → x<r → A x ⊆ B x) : Uses B j l r := by
  obtain ⟨S,c,e,u⟩ := h
  refine ⟨S,c.trans kj,?_,u⟩
  intro t ht
  obtain ⟨ll,rr,g⟩ := e t ht
  exact ⟨ll,rr,fun x xl xr => b _ (ll.trans xl) (lt_of_lt_of_le xr rr) (g _ xl xr)⟩

private def shift (s : ℕ) (p : Key) : Key := (s+p.1,s+p.2)
private theorem shifted {A : Bank} (s : ℕ) (h : Uses A k l r)
    (u : ∀ x, s+l≤x → x<s+r → (A (x-s)).image (shift s) ⊆ B x) : Uses B k (s+l) (s+r) := by
  obtain ⟨S,c,e,v⟩ := h
  refine ⟨S.image (shift s),card_image_le.trans c,?_,?_⟩
  · intro q hq;obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨ll,rr,ok⟩ := e _ hp
    refine ⟨Nat.add_le_add_left ll _,Nat.add_le_add_left rr _,?_⟩
    intro x xl xr;simp only [shift] at *
    exact u x (by omega) (by omega) (mem_image_of_mem _ (show p ∈ A (x-s) from ok _ (by omega) (by omega)))
  · intro x xl xr
    obtain ⟨p,hp,xp,px⟩ := v (x-s) (by omega) (by omega)
    exact ⟨_,mem_image_of_mem _ hp,by simp [shift];omega,by simp [shift];omega⟩

private def scale (s : ℕ) (p : Key) : Key := (p.1*s,p.2*s)
private theorem scaled {A : Bank} (s : ℕ) (sp : 0<s) (h : Uses A k l r)
    (u : ∀ x, (A (x/s)).image (scale s) ⊆ B x) : Uses B k (l*s) (r*s) := by
  obtain ⟨S,c,e,v⟩ := h
  refine ⟨S.image (scale s),card_image_le.trans c,?_,?_⟩
  · intro q hq;obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨ll,rr,ok⟩ := e _ hp
    exact ⟨Nat.mul_le_mul_right _ ll,Nat.mul_le_mul_right _ rr,
      fun x xl xr => u x (mem_image_of_mem _ (show p ∈ A (x/s) from ok _
        ((Nat.le_div_iff_mul_le sp).mpr xl) ((Nat.div_lt_iff_lt_mul sp).mpr xr)))⟩
  · intro x xl xr
    obtain ⟨p,hp,xp,px⟩ := v (x/s) ((Nat.le_div_iff_mul_le sp).mpr xl) ((Nat.div_lt_iff_lt_mul sp).mpr xr)
    exact ⟨_,mem_image_of_mem _ hp,(Nat.le_div_iff_mul_le sp).mp xp,(Nat.div_lt_iff_lt_mul sp).mp px⟩

/-- One key on each side of the first binary cut straddled by the interval. -/
private theorem two (n : ℕ) : ∃ B, Load B (8*n+1) ∧ Covers B 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · let A : Bank := fun _ => {(0,1)}
      refine ⟨A,fun _ => by simp [A],?_⟩
      intro l r _ _;apply relax (k:=1) (A:=A) _ (by decide) (fun _ _ _ => Subset.rfl)
      apply one;intro x xl xr;simp [A];omega
    let t := n/2
    have h1 : t<n := by unfold t;omega
    have h2 : n-t<n := by unfold t;omega
    obtain ⟨P,hP,cP⟩ := ih t h1
    obtain ⟨Q,hQ,cQ⟩ := ih (n-t) h2
    let B : Bank := fun x => if x<t then P x ∪ (range t).image (fun j => (j,t))
       else (Q (x-t)).image (shift t) ∪ (range (n-t)).image (fun j => (t,t+j+1))
    refine ⟨B,?_,?_⟩
    · intro x
      unfold B;split
      · have w := (card_union_le ..).trans (Nat.add_le_add (hP x)
          (card_image_le (s:=range t) (f:=fun j => (j,t))))
        refine w.trans ?_;rw [card_range];unfold t;omega
      · refine (card_union_le ..).trans ((Nat.add_le_add (card_image_le.trans (hQ _)) card_image_le).trans ?_)
        rw [card_range];unfold t;omega
    intro l r lr rn
    by_cases a : r ≤ t
    · exact relax (cP _ _ lr a) le_rfl (fun x _ xr => by
        simp only [B,if_pos (by omega : x<t)];exact subset_union_left)
    by_cases b : t ≤ l
    · have q := shifted (B:=B) t (cQ (l-t) (r-t) (by omega) (by omega)) (by
        intro x hx _;simp only [B,if_neg (by omega : ¬x<t)];exact subset_union_left)
      rwa [Nat.add_sub_of_le b,Nat.add_sub_of_le (le_of_not_ge a)] at q
    refine join (m:=t) (by omega) (by omega) (one ?_) (one ?_)
    · intro x _ xt;unfold B;rw [if_pos xt]
      exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (show l<t by omega)))
    · intro x xl _;unfold B;rw [if_neg (by omega : ¬x<t)]
      exact mem_union_right _ (mem_image.mpr ⟨r-t-1,mem_range.mpr (by omega),by simp;omega⟩)

private theorem lifted {s q k : ℕ} {Q : Bank} (sp : 0<s) (cap : Load Q D) (cov : Covers Q k q) :
    ∃ B, Load B (8*s+1+s+s+D) ∧ Covers B (k+2) (q*s) := by
  obtain ⟨T,th,tc⟩ := two s
  let B : Bank := fun x =>
    let base := x/s*s
    ((T (x-base)).image (shift base) ∪ (range s).image (fun j => (base+j,base+s))
      ∪ (range s).image (fun j => (base,base+j+1))) ∪ (Q (x/s)).image (scale s)
  refine ⟨B,?_,?_⟩
  · intro x
    refine (card_union_le ..).trans (Nat.add_le_add ?_ (card_image_le.trans (cap _)))
    refine (card_union_le ..).trans (Nat.add_le_add ?_ (card_image_le.trans_eq (card_range _)))
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (th _)) (card_image_le.trans_eq (card_range _)))
  intro l r lr rn
  let i := l/s
  let j := r/s
  have il : i*s≤l := Nat.div_mul_le_self _ _
  have jr : j*s≤r := Nat.div_mul_le_self _ _
  have li : l<(i+1)*s := (Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self _)
  have rj : r<(j+1)*s := (Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self _)
  have get (x d) (lx : d*s≤x) (xr : x<(d+1)*s) : x/s*s=d*s := by rw [Nat.div_eq_of_lt_le lx xr]
  by_cases same : r ≤ (i+1)*s
  · have u := shifted (B:=B) (i*s) (tc (l-i*s) (r-i*s) (by omega) (by rw [add_mul,one_mul] at same;omega)) (by
      intro x xl xr
      have z := get x i (by omega) (by omega)
      dsimp [B];rw [z];exact fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    rw [Nat.add_sub_of_le il,Nat.add_sub_of_le (il.trans lr)] at u
    exact relax u (by omega) (fun _ _ _ => Subset.rfl)
  have ij : i+1 ≤ j := (Nat.le_div_iff_mul_le sp).mpr (le_of_not_ge same)
  have jq : j≤q := le_of_not_gt (fun h => (Nat.mul_lt_mul_of_pos_right h sp).not_ge (jr.trans rn))
  have mid := scaled (B:=B) s sp (cov (i+1) j ij jq) (fun _ => subset_union_right)
  have left : Present B l ((i+1)*s) := by
    intro x xl xr
    have z := get x i (by omega) xr
    dsimp [B];rw [z];apply mem_union_left;apply mem_union_left;apply mem_union_right
    rw [add_mul,one_mul] at li ⊢
    exact mem_image.mpr ⟨l-i*s,mem_range.mpr (by omega),by simp [Nat.add_sub_of_le il]⟩
  have right : Present B (j*s) r := by
    intro x xl xr
    have z := get x j xl (xr.trans rj)
    dsimp [B];rw [z];apply mem_union_left;apply mem_union_right
    rw [add_mul,one_mul] at rj
    exact mem_image.mpr ⟨r-j*s-1,mem_range.mpr (by omega),by simp;omega⟩
  rw [show k+2=1+k+1 by omega]
  have mul := Nat.mul_le_mul_right s ij
  exact join (li.le.trans mul) jr (join li.le mul (one left) mid) (one right)

private theorem upper (k m : ℕ) (hk : 1≤k) (hm : 1≤m) :
    ∃ B, Load B (16*k*m^2) ∧ Covers B k (m^k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases a : k=1
    · subst k;rw [pow_one]
      refine ⟨fun _ => range (m+1) ×ˢ range (m+1),?_,?_⟩
      · intro x;rw [card_product,card_range];nlinarith
      · intro l r u v;apply one;intro x _ _;simp;omega
    by_cases b : k=2
    · subst k;obtain ⟨B,h,u⟩ := two (m^2)
      exact ⟨B,fun x => (h x).trans (by nlinarith),u⟩
    obtain ⟨Q,h,u⟩ := ih (k-2) (by omega) (by omega)
    obtain ⟨B,hB,cB⟩ := lifted (s:=m^2) (by positivity) h u
    have t : k-2+2=k := by omega
    rw [←pow_add,t] at cB
    refine ⟨B,fun x => (hB x).trans ?_,cB⟩
    nlinarith [congrArg (fun i => 16*i*m^2) t]
end IntervalKeys

theorem solution : IntervalKeys.Bounds := by
  exact ⟨IntervalKeys.lower, IntervalKeys.upper⟩
