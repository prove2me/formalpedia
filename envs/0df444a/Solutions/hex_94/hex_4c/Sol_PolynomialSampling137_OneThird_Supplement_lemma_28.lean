-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.lemma_28
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T06:41:04.502024+00:00
-- url     : https://prove2.me/submissions/a7b55012-cbd2-482d-b1d5-24a2635fb676

import Definitions.hex_be.hex_29.Def_PolynomialSampling137_OneThird_Supplement_Circuits

noncomputable section
open PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement Finset
namespace Elim88
abbrev B := ZMod 2
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

structure Mask (f : X → ℝ) : Prop where
  val : ∀ x, f x ≠ 0 → f x = 1 ∨ f x = -1
  tri : ∀ x y z, f x ≠ 0 → f y ≠ 0 → f z ≠ 0 →
    f (x+y+z) = f x * f y * f z

def Aff (g : X → Y) := ∀ x y z, g (x+y+z) = g x + g y + g z

lemma pull {f : Y → ℝ} (h : Mask f) {g : X → Y} (hg : Aff g) : Mask (fun x => f (g x)) :=
  ⟨fun x => h.val _, fun x y z hx hy hz => by rw [hg, h.tri _ _ _ hx hy hz]⟩

lemma cut {f : X → ℝ} (h : Mask f) {P : X → Prop} [DecidablePred P]
    (hP : ∀ x y z, P x → P y → P z → P (x+y+z)) :
    Mask (fun x => if P x then f x else 0) := by
  constructor
  · intro x hx
    split_ifs at * with he
    · exact h.val x hx
    · contradiction
  · intro x y z hx hy hz
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hx hy hz
    rw [if_pos hx.1, if_pos hy.1, if_pos hz.1, if_pos (hP _ _ _ hx.1 hy.1 hz.1)]
    exact h.tri _ _ _ hx.2 hy.2 hz.2

lemma two (x : B) : x+x=0 := by revert x; decide
lemma casesB (x : B) : x=0 ∨ x=1 := by revert x; decide

lemma difference (f : X × B → ℝ) (hf : Mask f) (hc : ∀ x : X, x+x=0) :
    ∃ (d : ℕ) (g : X → ℝ), Mask g ∧ ∀ x, f (x,1) - f (x,0) = 2^d * g x := by
  classical
  by_cases he : ∃ x, f (x,0) ≠ 0 ∧ f (x,1) ≠ 0
  · obtain ⟨x,h0,h1⟩ := he
    have flip (b : B) (y : X) (hy : f (y,b) ≠ 0) :
        f (y,b+1) = f (x,0) * f (x,1) * f (y,b) := by
      simpa [Prod.mk_add_mk, hc, add_comm (1:B)] using hf.tri _ _ _ h0 h1 hy
    have eq (y : X) : f (y,1) = f (x,0) * f (x,1) * f (y,0) := by
      by_cases h : f (y,0) = 0
      · rw [h,mul_zero]
        by_contra hy
        have H := flip 1 y hy
        rw [two,h] at H
        exact (mul_ne_zero (mul_ne_zero h0 h1) hy) H.symm
      · simpa using flip 0 y h
    by_cases h : f (x,0) * f (x,1) = 1
    · refine ⟨0,fun _ => 0, ⟨by simp, by simp⟩,fun y => ?_⟩
      rw [eq y,h]; ring
    · have hn : f (x,0) * f (x,1) = -1 := by
        rcases hf.val _ h0 with h'|h' <;> rcases hf.val _ h1 with h''|h'' <;> rw [h',h''] at h ⊢ <;> norm_num at *
      refine ⟨1,fun y => f (y,1),pull hf (g:=fun y => (y,1)) ?_,fun y => ?_⟩
      · intro a b c; simp [Prod.mk_add_mk, two]
      · dsimp only; rw [eq y,hn]; ring
  · push Not at he
    let g := fun x => f (x,1) - f (x,0)
    have rep (x : X) (hx : g x ≠ 0) : ∃ b : B, f (x,b) ≠ 0 := by
      by_cases h : f (x,0) = 0
      · exact ⟨1,by simpa [g,h] using hx⟩
      · exact ⟨0,h⟩
    let sign := fun b : B => if b = 0 then (-1:ℝ) else 1
    have rel (x : X) (b : B) (hb : f (x,b) ≠ 0) : g x = sign b * f (x,b) := by
      rcases casesB b with rfl|rfl
      · simp [g,sign,he x hb]
      · have h : f (x,0) = 0 := by by_contra h; exact hb (he x h)
        simp [g,sign,h]
    refine ⟨0,g,?_,by simp [g]⟩
    constructor
    · intro x hx
      obtain ⟨b,hb⟩ := rep x hx
      rw [rel x b hb]
      rcases hf.val _ hb with h|h <;> rw [h] <;> unfold sign <;> split <;> norm_num
    · intro x y z hx hy hz
      obtain ⟨a,ha⟩ := rep x hx
      obtain ⟨b,hb⟩ := rep y hy
      obtain ⟨c,hc'⟩ := rep z hz
      have ht := hf.tri _ _ _ ha hb hc'
      simp only [Prod.mk_add_mk] at ht
      have hn : f (x+y+z,a+b+c) ≠ 0 := ht.symm ▸ mul_ne_zero (mul_ne_zero ha hb) hc'
      have hs : sign (a+b+c) = sign a * sign b * sign c := by
        rcases casesB a with rfl|rfl <;> rcases casesB b with rfl|rfl <;>
          rcases casesB c with rfl|rfl <;> simp only [zero_add,add_zero,two] <;> norm_num [sign]
      rw [rel _ _ hn,ht,hs,rel _ _ ha,rel _ _ hb,rel _ _ hc']
      ring

lemma scale {m : ℕ} {x : ℝ} (h : SignedDyadic m x) (d : ℤ) :
    SignedDyadic m (2^d * x) := by
  obtain ⟨l,σ,j,hl,hs,rfl⟩ := h
  refine ⟨l,σ,fun i => d + j i,hl,hs,?_⟩
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  ring

lemma plus {m : ℕ} {x y : ℝ} (hx : SignedDyadic m x) (hy : SignedDyadic m y) :
    SignedDyadic (m+m) (x+y) := by
  obtain ⟨l,σ,j,hl,hs,rfl⟩ := hx
  obtain ⟨k,τ,p,hk,ht,rfl⟩ := hy
  refine ⟨l+k,Fin.append σ τ,Fin.append j p,by omega,?_,?_⟩
  · intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa using hs a
    · simpa using ht b
  · rw [Fin.sum_univ_add]
    simp

variable {s : ℕ}
lemma twice (x : Word s) : x+x=0 := by ext i; exact two _
lemma base {f : Word s → ℝ} (h : Mask f) : SignedDyadic 1 (∑ x, f x) := by
  classical
  by_cases hz : ∑ x, f x = 0
  · exact ⟨0,fun _ => 1, fun _ => 0,by decide,fun _ => Or.inl rfl,by simp [hz]⟩
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hz
  have he (b) (hb : f b ≠ 0) : f b = f a := by
    have ht (x) : f (a+b+x) = f a * f b * f x := by
      by_cases hx : f x = 0
      · rw [hx,mul_zero]
        by_contra hy
        have e := h.tri _ _ _ ha hb hy
        rw [← add_assoc,twice,zero_add,hx] at e
        exact (mul_ne_zero (mul_ne_zero ha hb) hy) e.symm
      · exact h.tri _ _ _ ha hb hx
    have hh := Fintype.sum_equiv (Equiv.addLeft (a+b)) (fun x => f a * f b * f x) f
      (fun x => (ht x).symm)
    rw [← mul_sum] at hh
    have hp := mul_right_cancel₀ hz (hh.trans (one_mul _).symm)
    rcases h.val a ha with e|e <;> rw [e] at hp ⊢ <;> linarith
  let H : AddSubgroup (Word s) := {
    carrier := {x | f (a+x) ≠ 0}
    zero_mem' := by simpa
    neg_mem' := by
      intro x hx
      rw [neg_eq_of_add_eq_zero_left (twice x)]
      exact hx
    add_mem' := by
      intro x y hx hy
      change f (a+(x+y)) ≠ 0
      have ht := h.tri _ _ _ ha (show f (a+x) ≠ 0 from hx) (show f (a+y) ≠ 0 from hy)
      rw [← add_assoc a a x,twice,zero_add,← add_assoc x a y,add_comm x a,add_assoc] at ht
      exact ht.symm ▸ mul_ne_zero (mul_ne_zero ha hx) hy }
  have hd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hsum : ∑ x, f x = (2:ℝ)^k * f a := by
    have hm : ∑ x, f x = ∑ x : Word s, if x ∈ H then f a else 0 := by
      symm
      apply Fintype.sum_equiv (Equiv.addLeft a)
      intro x
      change (if x ∈ H then f a else 0) = f (a+x)
      split
      · rename_i hmem; exact (he _ hmem).symm
      · rename_i hmem; exact (not_ne_iff.mp hmem).symm
    rw [hm,← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype]
    change (Fintype.card H : ℝ) * _ = _
    rw [hk]; norm_cast
  obtain ⟨c,hc,ec⟩ : ∃ c : ℤ, (c=1 ∨ c = -1) ∧ f a = c := by
    rcases h.val _ ha with ha'|ha'
    · exact ⟨1,Or.inl rfl,by simpa⟩
    · exact ⟨-1,Or.inr rfl,by simpa⟩
  exact ⟨1,fun _ => c,fun _ => k,le_rfl,fun _ => hc,by simp [hsum,ec,mul_comm]⟩

abbrev D (s : ℕ) := Word s × (ℕ → B)
def Good (v : Word s → D s) (n : ℕ) :=
  ∀ f : D s → ℝ, Mask f → SignedDyadic (2^n) (∑ x, f (v x))

def put (i : ℕ) (x : D s) (b : B) : D s :=
  (x.1,fun j => if j = i then b else x.2 j)
lemma putAff (i : ℕ) {g : D s → B} (hg : Aff g) : Aff (fun x => put i x (g x)) := by
  intro x y z
  apply Prod.ext
  · rfl
  · funext j; by_cases hj : j = i <;> simp [put,hj,hg x y z]

lemma skip {v : Word s → D s} {n : ℕ} (hv : Good v n) (i : ℕ)
    {g : D s → B} (hg : Aff g) : Good (fun x => put i (v x) (g (v x))) n :=
  fun _ hf => hv _ (pull hf (putAff i hg))

lemma step {v : Word s → D s} {n : ℕ} (hv : Good v n) (i : ℕ)
    (b : B) (g : D s → B)
    (hg : ∀ x y z, g x = 1 → g y = 1 → g z = 1 → g (x+y+z) = 1) :
    Good (fun x => put i (v x) (b + g (v x))) (n+1) := by
  intro f hf
  let F := fun p : D s × B => f (put i p.1 (b+p.2))
  have hF : Mask F := by
    apply pull hf (g:=fun p : D s × B => put i p.1 (b+p.2))
    intro x y z
    apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j = i
      · simp [put,hj]
        have h := two b
        calc
          _ = b + b + (b + (x.2+y.2+z.2)) := by rw [h, zero_add]
          _ = _ := by abel
      · simp [put,hj]
  obtain ⟨d,r,hr,e⟩ := difference F hF (by
    intro x; apply Prod.ext
    · exact twice _
    · funext j; exact two _)
  let R := fun x => if g x = 1 then r x else 0
  have hR : Mask R := cut hr (P:=fun x => g x = 1) hg
  have h0 : Mask (fun x => F (x,0)) :=
    pull hF (g:=fun x => (x,0)) (by intro x y z; simp [Prod.mk_add_mk])
  have eq (x : D s) : f (put i x (b + g x)) = F (x,0) + 2^d * R x := by
    change F (x,g x) = _
    unfold R
    rcases casesB (g x) with h|h
    · simp [h]
    · rw [h,if_pos rfl,← e x]; ring
  simp_rw [eq]
  rw [sum_add_distrib,← mul_sum,pow_succ,mul_two]
  exact plus (hv _ h0) (by simpa using scale (hv _ hR) (d:ℤ))

def val (a : Gate) (x : D s) : B :=
  match a with
  | .input i => if h : i < s then x.1 ⟨i,h⟩ else 0
  | .constant b => b
  | .neg j => 1 + x.2 j
  | .xor js => (js.map x.2).sum
  | .and js => (js.map x.2).prod
  | .or js => 1 + (js.map (fun j => 1 + x.2 j)).prod

lemma affineSum (js : List ℕ) : Aff (fun x : D s => (js.map x.2).sum) := by
  intro x y z
  induction js with
  | nil => simp
  | cons j js ih => simp only [List.map_cons,List.sum_cons,Prod.snd_add,Pi.add_apply] at ih ⊢; rw [ih]; abel

lemma prodTest (js : List ℕ) (g : ℕ → D s → B) (ag : ∀ j, Aff (g j)) (x y z : D s)
    (hx : (js.map (fun j => g j x)).prod = 1)
    (hy : (js.map (fun j => g j y)).prod = 1)
    (hz : (js.map (fun j => g j z)).prod = 1) :
    (js.map (fun j => g j (x+y+z))).prod = 1 := by
  have all (u : D s) (h : (js.map (fun j => g j u)).prod = 1) (j) (hj : j ∈ js) : g j u = 1 := by
    rcases casesB (g j u) with e|e
    · have hh : (0:B) ∈ (js.map (fun j => g j u)) := List.mem_map.mpr ⟨j,hj,e⟩
      exact False.elim (zero_ne_one ((List.prod_eq_zero hh).symm.trans h))
    · exact e
  apply List.prod_eq_one
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  rw [ag j,all x hx j hj,all y hy j hj,all z hz j hj,two,zero_add]

lemma gate {v : Word s → D s} {n : ℕ} (hv : Good v n) (i : ℕ) (a : Gate) :
    Good (fun x => put i (v x) (val a (v x))) (if a.nonlinear then n+1 else n) := by
  have neg (j : ℕ) : Aff (fun x : D s => 1 + x.2 j) := by
    intro x y z
    simp only [Prod.snd_add, Pi.add_apply]
    calc
      _ = (1:B)+1+(1+(x.2 j + y.2 j + z.2 j)) := by rw [two,zero_add]
      _ = _ := by abel
  cases a with
  | input j =>
    apply skip hv
    intro x y z
    by_cases h : j < s <;> simp [val,h]
  | constant b => exact skip hv i (g:=fun _ => b) (by intro x y z; rw [two,zero_add])
  | neg j => exact skip hv i (neg j)
  | xor js => exact skip hv i (affineSum js)
  | and js =>
    simpa only [Gate.nonlinear,if_true,val,zero_add] using
      step hv i 0 _ (prodTest js (fun j x => x.2 j) (fun _ _ _ _ => rfl))
  | or js => exact step hv i 1 _ (prodTest js (fun j x => 1 + x.2 j) neg)

lemma eval_eq (a : Gate) (x : D s) (l : List B)
    (h : ∀ j ∈ a.parents, x.2 j = l.getD j 0) : val a x = a.eval x.1 l := by
  cases a <;> simp only [Gate.parents,Gate.eval,val] at h ⊢
  · rw [h _ (by simp)]
  · rw [List.map_congr_left h]
  · rw [List.map_congr_left h]
  · congr 2
    apply List.map_congr_left
    intro j hj
    rw [h j hj]

def run (gs : List Gate) (x : Word s) : List B :=
  gs.foldl (fun v g => v ++ [g.eval x v]) []
lemma runSnoc (gs : List Gate) (a : Gate) (x : Word s) :
    run (gs++[a]) x = run gs x ++ [a.eval x (run gs x)] := by
  simp [run,List.foldl_append]
lemma lengthRun (gs : List Gate) (x : Word s) : (run gs x).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs a ih => simp [runSnoc,ih]

open Classical in
def cost (C : Circuit s) (n : ℕ) :=
  ((range n).filter (fun i => C.ancestor i ∧ (C.gates.getD i (.constant 0)).nonlinear = true)).card

lemma simulate (C : Circuit s) (n : ℕ) (hn : n ≤ C.gates.length) :
    ∃ v : Word s → D s, Good v (cost C n) ∧ (∀ x, (v x).1 = x) ∧
      ∀ x j, j < n → C.ancestor j → (v x).2 j = (run (C.gates.take n) x).getD j 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun x => (x,0),?_,fun _ => rfl,by simp⟩
    intro f hf
    simpa [cost] using base (s:=s) (pull hf (g:=fun x : Word s => (x,0))
      (by intro x y z; simp [Prod.mk_add_mk]))
  | succ n ih =>
    obtain ⟨v,hv,hx,hj⟩ := ih (by omega)
    have lt : n < C.gates.length := hn
    let a := C.gates[n]
    rw [List.take_succ_eq_append_getElem lt]
    have len (x : Word s) : (run (C.gates.take n) x).length = n := by
      rw [lengthRun,List.length_take,min_eq_left lt.le]
    have old (x : Word s) (j : ℕ) (hj' : j < n) (hj'' : C.ancestor j) :
        (v x).2 j = (run (C.gates.take n ++ [a]) x).getD j 0 := by
      rw [runSnoc,List.getD_append _ _ _ _ (by rwa [len])]
      exact hj x j hj' hj''
    by_cases ha : C.ancestor n
    · have co : cost C (n+1) = if a.nonlinear then cost C n + 1 else cost C n := by
        unfold cost
        rw [range_add_one,filter_insert]
        simp only [ha,true_and,List.getD_eq_getElem _ _ lt,a]
        split
        · exact card_insert_of_notMem (by simp)
        · rfl
      refine ⟨fun x => put n (v x) (val a (v x)),co.symm ▸ gate hv n a,hx,?_⟩
      intro x j hj' hj''
      change (if j = n then val a (v x) else (v x).2 j) = _
      split
      · rename_i e
        subst j
        rw [eval_eq a _ (run (C.gates.take n) x) (by
          intro k hk
          exact hj x k (C.earlier n lt k hk) (Relation.ReflTransGen.tail ha ⟨lt,hk⟩)),hx,runSnoc]
        rw [List.getD_eq_getElem _ _ (by simp [len]),List.getElem_append_right (by rw [len])]
        simp [len,a]
      · exact old x j (by omega) hj''
    · have co : cost C (n+1) = cost C n := by
        unfold cost
        rw [range_add_one,filter_insert]
        simp [ha]
      rw [co]
      refine ⟨v,hv,hx,fun x j hj' hj'' => old x j ?_ hj''⟩
      have : j ≠ n := fun e => ha (e ▸ hj'')
      omega

end Elim88
open Elim88 PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement Finset

theorem solution {s : ℕ} (q : ℕ) (f : Word s → ZMod 2)
    (hf : InCircuitClass q f) : SignedDyadic (2 ^ q) (acceptance f) := by
  obtain ⟨C,hq,rfl⟩ := hf
  obtain ⟨v,hv,_,he⟩ := simulate C C.gates.length le_rfl
  have hm : Mask (fun y : D s => bitReal (y.2 C.out.val)) := by
    constructor
    · intro x hx
      unfold bitReal at *
      split_ifs at * <;> simp_all
    · intro x y z hx hy hz
      simp [bitReal] at hx hy hz
      simp [bitReal,hx,hy,hz,two]
  have h := hv _ hm
  have heq (x : Word s) : (v x).2 C.out.val = C.eval x := by
    simpa [Circuit.eval,run] using he x C.out.val C.out.isLt Relation.ReflTransGen.refl
  simp_rw [heq] at h
  have h' := scale h (-(s:ℤ))
  rw [zpow_neg,zpow_natCast,mul_comm,← div_eq_mul_inv] at h'
  unfold acceptance uniformAverage
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  push_cast
  obtain ⟨l,σ,j,hl,hs,e⟩ := h'
  exact ⟨l,σ,j,hl.trans (Nat.pow_le_pow_right (by decide) (show cost C C.gates.length ≤ q from hq)),hs,e⟩

end
