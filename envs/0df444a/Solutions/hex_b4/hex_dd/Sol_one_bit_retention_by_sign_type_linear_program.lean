-- Prove2me | solution 1 for one_bit_retention_by_sign_type_linear_program
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:42:07.015138+00:00
-- url     : https://prove2.me/submissions/9d832ea1-7eae-4b83-abf6-266b607075f7

import Definitions.hex_3f.hex_b8.Def_B66P0501
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace P0501

private theorem sum_div' {ι : Type*} (s : Finset ι) (f : ι→ℝ) (q : ℝ) :
    (∑ i∈s,f i)/q=∑ i∈s,f i/q := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

private inductive Sign where | pos | neg | zero deriving DecidableEq

private noncomputable def tag (a : ℝ) : Sign := if 0<a then .pos else if a<0 then .neg else .zero

private theorem tagPos {a : ℝ} : tag a = .pos ↔ 0<a := by
  by_cases h : 0<a <;> by_cases hn : a<0 <;> simp [tag,h,hn]
private theorem tagNeg {a : ℝ} : tag a = .neg ↔ a<0 := by
  by_cases h : 0<a
  · simp [tag,h,not_lt_of_ge h.le]
  · simp [tag,h]
private theorem tagZero {a : ℝ} : tag a = .zero ↔ a=0 := by
  by_cases h : 0<a <;> by_cases hn : a<0 <;> simp [tag,h,hn,ne_of_gt,ne_of_lt]
  exact le_antisymm (le_of_not_gt h) (le_of_not_gt hn)

private abbrev Cl {k : ℕ} (x : Fin k → ℝ) (s : Sign) := {i : Fin k // tag (x i)=s}

private noncomputable def splitTag {k : ℕ} (x : Fin k → ℝ) :
    Cl x .pos ⊕ (Cl x .neg ⊕ Cl x .zero) ≃ Fin k where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun i := if hp : tag (x i)=.pos then .inl ⟨i,hp⟩ else
    if hn : tag (x i)=.neg then .inr (.inl ⟨i,hn⟩) else
      .inr (.inr ⟨i,by cases h : tag (x i) <;> simp_all⟩)
  left_inv := by
    rintro (p|(n|z))
    · simp [Sum.elim,p.property]
    · simp [Sum.elim,n.property]
    · simp [Sum.elim,z.property]
  right_inv := by
    intro i
    dsimp only
    split <;> first | rfl | split <;> rfl

private theorem massParts {k : ℕ} (x : Fin k → ℝ) :
    mass x = ∑ i : Cl x .pos, x i.val := by
  unfold mass
  rw [←(splitTag x).sum_comp (fun i => max (x i) 0)]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i : Cl x .pos, max (x i.val) 0)+((∑ i : Cl x .neg, max (x i.val) 0)
    +(∑ i : Cl x .zero, max (x i.val) 0))=_
  have P (i : Cl x .pos) : max (x i.val) 0=x i.val := max_eq_left (tagPos.mp i.property).le
  have N (i : Cl x .neg) : max (x i.val) 0=0 := max_eq_right (tagNeg.mp i.property).le
  have Z (i : Cl x .zero) : max (x i.val) 0=0 := by rw [tagZero.mp i.property,max_self]
  simp [P,N,Z]

private theorem negParts {k : ℕ} (x : Fin k → ℝ) (h : normalized x) :
    (∑ i : Cl x .neg,x i.val)= -1 := by
  have H := h.1
  rw [←(splitTag x).sum_comp x,Fintype.sum_sum_type,Fintype.sum_sum_type] at H
  change (∑ i : Cl x .pos, x i.val)+((∑ i : Cl x .neg,x i.val)+(∑ i : Cl x .zero,x i.val))=0 at H
  simp only [show (∑ i : Cl x .zero,x i.val)=0 from Finset.sum_eq_zero (fun i _ => tagZero.mp i.property),
    add_zero,←massParts] at H
  linarith [h.2]

private noncomputable def kindOf {k : ℕ} (x : Fin k → ℝ) (h : normalized x) : Kind k := by
  have p : 0<Fintype.card (Cl x .pos) := Nat.pos_of_ne_zero fun z => by
    have emp := Fintype.card_eq_zero_iff.mp z
    letI := emp
    have H := h.2
    rw [massParts,Fintype.sum_empty] at H
    norm_num at H
  have n : 0<Fintype.card (Cl x .neg) := Nat.pos_of_ne_zero fun z => by
    have emp := Fintype.card_eq_zero_iff.mp z
    letI := emp
    have H := negParts x h
    rw [Fintype.sum_empty] at H
    norm_num at H
  have C := Fintype.card_congr (splitTag x)
  simp only [Fintype.card_sum,Fintype.card_fin] at C
  have hp : Fintype.card (Cl x .pos)<k+1 := by omega
  have hn : Fintype.card (Cl x .neg)<k+1 := by omega
  have pc : Fintype.card (Cl x .pos)+Fintype.card (Cl x .neg)≤k := by omega
  exact ⟨(⟨_,hp⟩,⟨_,hn⟩),p,n,pc⟩

private noncomputable def orderBySign {k : ℕ} (x : Fin k → ℝ) (h : normalized x) :
    Fin k ≃ Block k (kindOf x h) :=
  (splitTag x).symm.trans (Equiv.sumCongr (Fintype.equivFinOfCardEq rfl)
    (Equiv.sumCongr (Fintype.equivFinOfCardEq rfl) (Fintype.equivFinOfCardEq (by
      have C := Fintype.card_congr (splitTag x)
      simp only [Fintype.card_sum,Fintype.card_fin] at C
      change Fintype.card (Cl x .zero)=k-(Fintype.card (Cl x .pos)+Fintype.card (Cl x .neg))
      omega))))

private noncomputable def preserving {k : ℕ} (x : Fin k → ℝ) : Subgroup (Equiv.Perm (Fin k)) where
  carrier := {σ | ∀ i, tag (x (σ i)) = tag (x i)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb i
    exact (ha (b i)).trans (hb i)
  inv_mem' := by
    intro a ha i
    have H := (ha (a.symm i)).symm
    simpa using H

private noncomputable instance {k : ℕ} (x : Fin k → ℝ) : Fintype (preserving x) := Fintype.ofFinite _

private noncomputable def avg {k : ℕ} (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  (∑ σ : preserving x,x (σ.val i))/Fintype.card (preserving x)

private theorem avgSame {k : ℕ} (x : Fin k → ℝ) {i j : Fin k} (h : tag (x i)=tag (x j)) :
    avg x i = avg x j := by
  classical
  let τ : preserving x := ⟨Equiv.swap i j,Equiv.apply_swap_eq_self (v:=fun i => tag (x i)) h⟩
  unfold avg
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  change x (σ.val i) = x (σ.val (Equiv.swap i j j))
  rw [Equiv.swap_apply_right]

private theorem avgClass {k : ℕ} (x : Fin k → ℝ) (s : Sign) :
    (∑ i : Cl x s, avg x i.val) = ∑ i : Cl x s,x i.val := by
  classical
  let C := Fintype.card (preserving x)
  have c0 : (C:ℝ)≠0 := by have := Fintype.card_pos (α:=preserving x); positivity
  have sub (σ : preserving x) : (∑ i : Cl x s, x (σ.val i.val))=∑ i : Cl x s,x i.val := by
    let E : Cl x s ≃ Cl x s :=
      { toFun := fun i => ⟨σ.val i.val,(σ.property i.val).trans i.property⟩
        invFun := fun i => ⟨(σ⁻¹).val i.val,((σ⁻¹).property i.val).trans i.property⟩
        left_inv := fun i => Subtype.ext (σ.val.symm_apply_apply i.val)
        right_inv := fun i => Subtype.ext (σ.val.apply_symm_apply i.val) }
    exact E.sum_comp (fun i => x i.val)
  unfold avg
  rw [←sum_div',Finset.sum_comm]
  simp only [sub,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change ((C:ℝ)*(∑ i : Cl x s,x i.val))/(C:ℝ)=_
  field_simp

private theorem avgValue {k : ℕ} (x : Fin k → ℝ) (s : Sign) (i : Cl x s) :
    avg x i.val = (∑ j : Cl x s,x j.val) / Fintype.card (Cl x s) := by
  have S := avgClass x s
  have E : ∀ j : Cl x s, avg x j.val=avg x i.val := fun j => avgSame x (j.property.trans i.property.symm)
  simp only [E,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at S
  have H : 0<(Fintype.card (Cl x s):ℝ) := by
    letI : Nonempty (Cl x s) := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  apply (eq_div_iff H.ne').mpr
  simpa [mul_comm] using S

private theorem avgPrototype {k : ℕ} (x : Fin k → ℝ) (h : normalized x) :
    avg x = prototype (kindOf x h) ∘ ((orderBySign x h).trans (blocks (kindOf x h)).symm) := by
  funext i
  obtain ⟨j,rfl⟩ := (splitTag x).surjective i
  rcases j with i|(i|i)
  · change avg x i.val = _
    simp only [Function.comp_apply,prototype,Equiv.trans_apply,Equiv.apply_symm_apply,orderBySign,
      Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]
    exact (avgValue x .pos i).trans (by rw [←massParts,h.2]; rfl)
  · change avg x i.val = _
    simp only [Function.comp_apply,prototype,Equiv.trans_apply,Equiv.apply_symm_apply,orderBySign,
      Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr,Sum.map_inl]
    exact (avgValue x .neg i).trans (by rw [negParts x h,neg_div]; rfl)
  · change avg x i.val = _
    simp only [Function.comp_apply,prototype,Equiv.trans_apply,Equiv.apply_symm_apply,orderBySign,
      Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]
    rw [avgValue x .zero i]
    simp only [show (∑ j : Cl x .zero,x j.val)=0 from Finset.sum_eq_zero (fun j _ => tagZero.mp j.property),zero_div]

private theorem permEvent {k : ℕ} (A : Finset (Fin k)) (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    event A (x ∘ σ)=event (A.map σ.toEmbedding) x := by simp [event]

private theorem rowInput {k : ℕ} (A : Finset (Fin k)) (x : Fin k → ℝ) (τ : Equiv.Perm (Fin k)) :
    row A (x ∘ τ)=row A x := by
  unfold row
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun (σ : Equiv.Perm (Fin k)) => |event A (x ∘ σ)|)

private theorem rowMap {k : ℕ} (A : Finset (Fin k)) (x : Fin k → ℝ) (τ : Equiv.Perm (Fin k)) :
    row (A.map τ.toEmbedding) x=row A x := by
  unfold row
  congr 1
  simp only [←permEvent]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun (σ : Equiv.Perm (Fin k)) => |event A (x ∘ σ)|)

private theorem rowJensen {k : ℕ} (A : Finset (Fin k)) (x : Fin k → ℝ) :
    row A (avg x) ≤ row A x := by
  classical
  let C : ℝ := Fintype.card (preserving x)
  have cpos : 0<C := by unfold C; exact_mod_cast Fintype.card_pos (α:=preserving x)
  have h (σ : Equiv.Perm (Fin k)) : |event A (avg x ∘ σ)| ≤
      (∑ τ : preserving x, |event A (fun i => x (τ.val (σ i)))|)/C := by
    have eq : event A (avg x ∘ σ)=(∑ τ : preserving x,event A (fun i => x (τ.val (σ i))))/C := by
      simp only [event,Function.comp_apply,avg]
      rw [←sum_div',Finset.sum_comm]
    rw [eq,abs_div,abs_of_pos cpos]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) cpos.le
  unfold row
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum (fun σ _ => h σ)).trans_eq ?_
  rw [←sum_div',Finset.sum_comm]
  have reindex (τ : preserving x) :
      (∑ σ : Equiv.Perm (Fin k), |event A (fun i => x (τ.val (σ i)))|)=
      ∑ σ : Equiv.Perm (Fin k), |event A (x ∘ σ)| :=
    Equiv.sum_comp (Equiv.mulLeft τ.val) (fun (σ : Equiv.Perm (Fin k)) => |event A (x ∘ σ)|)
  simp_rw [reindex]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change C*(∑ σ : Equiv.Perm (Fin k),|event A (x ∘ σ)|)/C=_
  field_simp

private theorem prototypeNormal {k : ℕ} (t : Kind k) : normalized (prototype t) := by
  have p : (t.val.1.val:ℝ)≠0 := by exact_mod_cast t.property.1.ne'
  have n : (t.val.2.val:ℝ)≠0 := by exact_mod_cast t.property.2.1.ne'
  have ep : 0≤(1:ℝ)/(t.val.1.val:ℝ) := by positivity
  have en : 0≤(1:ℝ)/(t.val.2.val:ℝ) := by positivity
  refine ⟨?_,?_⟩
  · rw [←(blocks t).symm.sum_comp (prototype t),Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [prototype,Equiv.apply_symm_apply,Finset.sum_const,nsmul_eq_mul,p,n]
  · unfold mass
    rw [←(blocks t).symm.sum_comp (fun i => max (prototype t i) 0),Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [prototype,Equiv.apply_symm_apply,max_eq_left ep,max_eq_right (neg_nonpos.mpr en),nsmul_eq_mul,p]

private theorem firstCard {k j : ℕ} (h : j≤k) : (first k j).card=j := by
  let E : Fin j ↪ Fin k := ⟨Fin.castLE h,Fin.castLE_injective h⟩
  have eq : first k j=(Finset.univ : Finset (Fin j)).map E := by
    ext i
    constructor
    · intro hi
      have l : i.val<j := (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i.val,l⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · rintro hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.isLt⟩
  simp [eq]

private theorem sameSize {k : ℕ} {A B : Finset (Fin k)} (h : A.card=B.card) :
    ∃ τ : Equiv.Perm (Fin k), A.map τ.toEmbedding=B := by
  classical
  let E : {x // x∈A} ≃ {x // x∈B} := Fintype.equivOfCardEq (by simpa using h)
  let G : {x // x∉A} ≃ {x // x∉B} := Fintype.equivOfCardEq (by
     simp only [←Finset.mem_compl, Fintype.card_coe,Finset.card_compl,h])
  let τ : Equiv.Perm (Fin k) := (Equiv.sumCompl (·∈A)).symm.trans
    ((Equiv.sumCongr E G).trans (Equiv.sumCompl (·∈B)))
  have forward (i : Fin k) : i∈A ↔ τ i∈B := by
    by_cases hi : i∈A
    · exact iff_of_true hi (by simpa [τ,hi] using (E ⟨i,hi⟩).property)
    · exact iff_of_false hi (by simpa [τ,hi] using (G ⟨i,hi⟩).property)
  refine ⟨τ,?_⟩
  ext i
  obtain ⟨j,rfl⟩ := τ.surjective i
  exact (by simp only [Finset.mem_map,Equiv.toEmbedding_apply,τ.injective.eq_iff,exists_eq_right]; exact forward j)

private theorem rowComp {k : ℕ} (A : Finset (Fin k)) (x : Fin k → ℝ) (h : (∑ i,x i)=0) :
    row Aᶜ x=row A x := by
  unfold row
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have E := Finset.sum_compl_add_sum A (x ∘ σ)
  have e0 : event Aᶜ (x ∘ σ)+event A (x ∘ σ)=0 := E.trans ((Equiv.sum_comp σ x).trans h)
  have N : event Aᶜ (x ∘ σ)= -event A (x ∘ σ) := eq_neg_of_add_eq_zero_left e0
  rw [N,abs_neg]

private theorem rowBound {k : ℕ} {B : ℝ} {w : Kind k→ℝ}
    (hw : ∀ j≤k/2, (∑ t,w t*row (first k j) (prototype t))≤B) (A : Finset (Fin k)) :
    (∑ t,w t*row A (prototype t))≤B := by
  have low (S : Finset (Fin k)) (H : S.card≤k/2) : (∑ t,w t*row S (prototype t))≤B := by
    have C : S.card≤k := by simpa using S.card_le_univ
    obtain ⟨τ,e⟩ := sameSize ((firstCard C).symm : S.card=(first k S.card).card)
    have r (t : Kind k) : row S (prototype t)=row (first k S.card) (prototype t) := by
      rw [←e,rowMap]
    simpa only [r] using hw S.card H
  by_cases H : A.card≤k/2
  · exact low A H
  · have C : Aᶜ.card≤k/2 := by
      have D := Finset.card_compl A
      simp at D
      omega
    have E (t : Kind k) := rowComp A (prototype t) (prototypeNormal t).1
    simpa only [E] using low Aᶜ C

private theorem sumPosScale {k : ℕ} (x : Fin k→ℝ) {c : ℝ} (h : 0≤c) :
    mass (fun i => c*x i)=c*mass x := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : 0≤x i
  · simp [max_eq_left e,max_eq_left (mul_nonneg h e)]
  · have e' := le_of_not_ge e
    simp [max_eq_right e',max_eq_right (mul_nonpos_of_nonneg_of_nonpos h e')]

private theorem eventScale {k : ℕ} (A : Finset (Fin k)) (x : Fin k→ℝ) (c : ℝ) :
    event A (fun i => c*x i)=c*event A x := by simp [event,Finset.mul_sum]

private theorem zeroMass {k : ℕ} {x : Fin k→ℝ} (m : mass x=0) (h : (∑ i,x i)=0) : x=0 := by
  have n (i : Fin k) : x i≤0 := by
    have H := Finset.single_le_sum (f:=fun j => max (x j) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
    exact (le_max_left _ _).trans (H.trans_eq m)
  funext i
  have J := Finset.sum_nonpos (s:=(Finset.univ : Finset (Fin k)).erase i) (fun j _ => n j)
  have E := Finset.sum_erase_add (s:=Finset.univ) (f:=x) (Finset.mem_univ i)
  rw [h] at E
  change x i=0
  linarith [n i]

private theorem absBound {k : ℕ} {x : Fin k→ℝ} (h : normalized x) (i : Fin k) : |x i|≤1 := by
  have a := Finset.single_le_sum (f:=fun j => max (x j) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  have E : (∑ j, max (-(x j)) 0) = 1 := by
    have E' (a : ℝ) : max (-a) 0=max a 0-a := by
      by_cases hn : 0≤a
      · rw [max_eq_left hn,max_eq_right (neg_nonpos.mpr hn),sub_self]
      · have hp := le_of_not_ge hn
        rw [max_eq_right (le_of_not_ge hn),max_eq_left (neg_nonneg.mpr hp),zero_sub]
    simp only [E',Finset.sum_sub_distrib,h.1,sub_zero]
    exact h.2
  have b := Finset.single_le_sum (f:=fun j => max (-(x j)) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  change max (x i) 0≤mass x at a
  rw [h.2] at a
  rw [E] at b
  exact abs_le.mpr ⟨by linarith [le_max_left (-(x i)) 0],(le_max_left _ _).trans a⟩

private theorem fromExperiment {k : ℕ} (hk : 2≤k) {B : ℝ} (F : feasible k B) : lp k B := by
  classical
  obtain ⟨r,P,Q,_,_,_,same,TVpos,good⟩ := F
  let d (z : Fin r) : Fin k→ℝ := P z-Q z
  let u (z : Fin r) := mass (d z)
  let TV := ∑ z,u z
  change 0<TV at TVpos
  have h0 (z : Fin r) : 0≤u z := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have d0 (z : Fin r) : (∑ i,d z i)=0 := by simp [d,Pi.sub_apply,Finset.sum_sub_distrib,same]
  let fallback : Kind k := ⟨(⟨1,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one,Nat.zero_lt_one,hk⟩
  let x (z : Fin r) : Fin k→ℝ := if u z=0 then prototype fallback else fun i => (u z)⁻¹*d z i
  have norm (z : Fin r) : normalized (x z) := by
    by_cases g : u z=0
    · simpa [x,g] using prototypeNormal fallback
    · change normalized (if u z=0 then _ else _)
      rw [if_neg g]
      exact ⟨by rw [←Finset.mul_sum,d0,mul_zero],by rw [sumPosScale _ (inv_nonneg.mpr (h0 z))]; exact inv_mul_cancel₀ g⟩
  have recover (z : Fin r) : d z=fun i => u z*x z i := by
    funext i
    by_cases g : u z=0
    · have e := congrFun (zeroMass g (d0 z)) i
      simpa [g] using e
    · simp [x,g,←mul_assoc,mul_inv_cancel₀ g]
  let w (z : Fin r) := u z/TV
  have w0 (z : Fin r) : 0≤w z := div_nonneg (h0 z) TVpos.le
  have w1 : (∑ z,w z)=1 := by
    unfold w
    rw [←sum_div']
    exact div_self TVpos.ne'
  have wb (A : Finset (Fin k)) : (∑ z,w z*|event A (x z)|)≤B := by
    have G (z : Fin r) : w z*|event A (x z)| = |event A (d z)|/TV := by
      rw [recover z,eventScale,abs_mul,abs_of_nonneg (h0 z)]
      unfold w; ring
    simp only [G,←sum_div']
    exact (div_le_iff₀ TVpos).2 (good A)
  have wr (A : Finset (Fin k)) : (∑ z,w z*row A (x z))≤B := by
    let C : ℝ := Fintype.card (Equiv.Perm (Fin k))
    have cp : 0<C := by unfold C; exact_mod_cast Fintype.card_pos (α:=Equiv.Perm (Fin k))
    unfold row
    simp only [←mul_div_assoc,Finset.mul_sum,←sum_div']
    rw [Finset.sum_comm]
    apply (div_le_iff₀ cp).2
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin k), B := Finset.sum_le_sum (fun σ _ => by simpa only [permEvent] using wb (A.map σ.toEmbedding))
      _ = _ := by simp [C,nsmul_eq_mul,mul_comm]
  let t (z : Fin r) := kindOf (x z) (norm z)
  let v (d' : Kind k) := ∑ z, if t z=d' then w z else 0
  have push (f : Kind k→ℝ) : (∑ d',v d'*f d')=∑ z,w z*f (t z) := by
    unfold v
    simp only [Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨v,fun d' => Finset.sum_nonneg (fun z _ => by split <;> simp [w0 z]),?_,?_⟩
  · have e := push (fun _ => 1)
    simpa only [mul_one,w1] using e
  · intro j _
    rw [push]
    refine (Finset.sum_le_sum ?_).trans (wr (first k j))
    intro z _
    apply mul_le_mul_of_nonneg_left _ (w0 z)
    have H := rowJensen (first k j) (x z)
    rw [avgPrototype (x z) (norm z),rowInput] at H
    exact H

private theorem toExperiment {k : ℕ} (hk : 2≤k) {B : ℝ} (L : lp k B) : feasible k B := by
  classical
  obtain ⟨w,w0,w1,wb⟩ := L
  let I := Kind k × Equiv.Perm (Fin k)
  let r := Fintype.card I
  let E : Fin r ≃ I := (Fintype.equivFinOfCardEq rfl).symm
  let C : ℝ := Fintype.card (Equiv.Perm (Fin k))
  have cp : 0<C := by unfold C; exact_mod_cast Fintype.card_pos (α:=Equiv.Perm (Fin k))
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  let u (z : Fin r) := w (E z).1/C
  let x (z : Fin r) := prototype (E z).1 ∘ (E z).2
  have u0 (z : Fin r) : 0≤u z := div_nonneg (w0 _) cp.le
  have u1 : (∑ z,u z)=1 := by
    rw [←E.symm.sum_comp u,Fintype.sum_prod_type]
    simp only [u,Equiv.apply_symm_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have ee (t : Kind k) : C*(w t/C)=w t := by field_simp
    change (∑ t,C*(w t/C))=1
    simp only [ee,w1]
  have xn (z : Fin r) : normalized (x z) := by
    exact ⟨(Equiv.sum_comp (E z).2 _).trans (prototypeNormal _).1,
      (Equiv.sum_comp (E z).2 (fun i => max (prototype (E z).1 i) 0)).trans (prototypeNormal _).2⟩
  have X (A : Finset (Fin k)) : (∑ z,u z*|event A (x z)|)≤B := by
    rw [←E.symm.sum_comp (fun z => u z*|event A (x z)|),Fintype.sum_prod_type]
    have ee (t : Kind k) : (∑ σ : Equiv.Perm (Fin k),(w t/C)*|event A (prototype t ∘ σ)|)=w t*row A (prototype t) := by
      rw [←Finset.mul_sum,row]
      ring
    simpa only [u,x,Equiv.apply_symm_apply,ee] using rowBound wb A
  let P (z : Fin r) (i : Fin k) := u z*(1+x z i/2)/k
  let Q (z : Fin r) (i : Fin k) := u z*(1-x z i/2)/k
  have Psum (z : Fin r) : (∑ i,P z i)=u z := by
    simp only [P,←sum_div',←Finset.mul_sum,Finset.sum_add_distrib,(xn z).1,
      zero_div,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp
  have Qsum (z : Fin r) : (∑ i,Q z i)=u z := by
    simp only [Q,←sum_div',←Finset.mul_sum,Finset.sum_sub_distrib,(xn z).1,
      zero_div,sub_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp
  have delta (z : Fin r) : P z-Q z=fun i => (u z/k)*x z i := by
    funext i
    change u z*(1+x z i/2)/k-u z*(1-x z i/2)/k=(u z/k)*x z i
    ring
  have D : (∑ z,mass (P z-Q z))=(1:ℝ)/k := by
    simp only [delta,sumPosScale _ (div_nonneg (u0 _) kp.le),(xn _).2,mul_one,←sum_div',u1]
  refine ⟨r,P,Q,?_,by simp only [Psum,u1],by simp only [Qsum,u1],fun z => (Psum z).trans (Qsum z).symm,?_⟩
  · intro z i
    obtain ⟨a,b⟩ := abs_le.mp (absBound (xn z) i)
    exact ⟨div_nonneg (mul_nonneg (u0 z) (by linarith)) kp.le,
      div_nonneg (mul_nonneg (u0 z) (by linarith)) kp.le⟩
  · dsimp only
    rw [D]
    refine ⟨div_pos zero_lt_one kp,?_⟩
    intro A
    have ee (z : Fin r) : |event A (P z-Q z)|=(u z*|event A (x z)|)/k := by
      rw [delta,eventScale,abs_mul,abs_of_nonneg (div_nonneg (u0 z) kp.le)]
      ring
    rw [show B*(1/(k:ℝ))=B/(k:ℝ) by ring]
    simpa only [ee,←sum_div'] using div_le_div_of_nonneg_right (X A) kp.le

end P0501

open P0501

theorem solution (k : ℕ) (hk : 2≤k) (B : ℝ) : feasible k B ↔ lp k B := by
  exact ⟨P0501.fromExperiment hk,P0501.toExperiment hk⟩
