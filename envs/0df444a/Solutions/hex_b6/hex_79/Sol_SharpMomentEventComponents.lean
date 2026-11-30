-- Prove2me | solution 1 for SharpMomentEventComponents
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:41:49.53314+00:00
-- url     : https://prove2.me/submissions/7278d33b-6b2c-46a0-800e-ddb36c598f0d

import Definitions.hex_36.hex_36.Def_B66S0307

open scoped BigOperators
open Polynomial

noncomputable section

namespace MomentClusters

/-- Convexly combining two laws preserves every prescribed moment. -/
theorem sameMoments_mix {n r : ℕ} {x : Fin n → ℝ} {p q s : Law n}
    (hp : SameMoments r x p q) (hs : SameMoments r x p s)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SameMoments r x p (mix t ht0 ht1 q s) := by
  intro k
  simp only [mix]
  simp_rw [add_mul,mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hp k, ← hs k]
  ring

/-- Event mass is affine under the same convex combination of laws. -/
theorem eventMass_mix {n : ℕ} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : Law n) (A : Finset (Fin n)) :
    eventMass (mix t ht0 ht1 p q) A =
      t * eventMass p A + (1 - t) * eventMass q A := by
  simp only [eventMass, mix]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- The attainable probabilities of a fixed event form a convex subset of `ℝ`.
This follows from the actual moment equations, not from a supplied interval cover. -/
theorem attainableEventMasses_convex {n r : ℕ} (x : Fin n → ℝ)
    (p : Law n) (A : Finset (Fin n)) {a b : ℝ}
    (ha : a ∈ attainableEventMasses r x p A)
    (hb : b ∈ attainableEventMasses r x p A)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * a + (1 - t) * b ∈ attainableEventMasses r x p A := by
  rcases ha with ⟨q, hq, rfl⟩
  rcases hb with ⟨s, hs, rfl⟩
  refine ⟨mix t ht0 ht1 q s, sameMoments_mix hq hs t ht0 ht1, ?_⟩
  exact eventMass_mix t ht0 ht1 q s A

private theorem massZero {n : ℕ} (p : Law n) {i : Fin n} (h : i∉support p) :
    p.mass i=0 := le_antisymm (le_of_not_gt (by simpa [support] using h)) (p.nonnegative i)

private theorem nullSum {n r : ℕ} {x : Fin n→ℝ} {v : Fin n→ℝ} (h : momentNull r x v) :
    (∑ i,v i)=0 := by simpa using h ⟨0,by omega⟩

private theorem lawRefl {n r : ℕ} {x : Fin n→ℝ} (p : Law n) : SameMoments r x p p := fun _ => rfl

private theorem lawTrans {n r : ℕ} {x : Fin n→ℝ} {p q s : Law n}
    (hq : SameMoments r x p q) (hs : SameMoments r x q s) :
    SameMoments r x p s := fun k => (hq k).trans (hs k)

private theorem diffNull {n r : ℕ} {x : Fin n→ℝ} {p q : Law n}
    (h : SameMoments r x p q) : momentNull r x (fun i => q.mass i-p.mass i) := by
  intro k
  simp only [sub_mul,Finset.sum_sub_distrib,← h k,sub_self]

private theorem null_dep {n r : ℕ} (x : Fin n→ℝ) (s : Finset (Fin n)) (hs : r+1<s.card) :
    ∃ v : Fin n→ℝ, momentNull r x v ∧ (∀ i∉s,v i=0) ∧ ∃ i,v i≠0 := by
  classical
  let a (i : s) (k : Fin (r+1)) := x i ^ (k:ℕ)
  have d : ¬ LinearIndependent ℝ a := by
    intro h
    have H := h.fintype_card_le_finrank
    have C : s.card ≤ r+1 := by simpa using H
    omega
  obtain ⟨v,V,i,hi⟩ := Fintype.not_linearIndependent_iff.mp d
  let f (i : Fin n) := if h : i∈s then v ⟨i,h⟩ else 0
  refine ⟨f,?_,fun i h => dif_neg h,⟨i,by simpa [f,i.2] using hi⟩⟩
  intro k
  have eq : (∑ j : s, v j * x j ^ (k:ℕ))=0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,a] using congrFun V k
  have E : (∑ j,f j*x j^(k:ℕ))=∑ j∈s,f j*x j^(k:ℕ) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp [f,hj]
  rw [E,← Finset.sum_coe_sort]
  rw [← eq]
  exact Finset.sum_congr rfl (fun j _ => by simp [f,j.property])

private theorem null_neg {n r : ℕ} {x : Fin n→ℝ} {v : Fin n→ℝ} (hv : momentNull r x v) :
    momentNull r x (fun i => -v i) := by
  intro k
  simp only [neg_mul,Finset.sum_neg_distrib,hv k,neg_zero]

private theorem null_combo {n r : ℕ} {x : Fin n→ℝ} {u v : Fin n→ℝ}
    (hu : momentNull r x u) (hv : momentNull r x v) (t : ℝ) :
    momentNull r x (fun i => u i-t*v i) := by
  intro k
  simp_rw [sub_mul,mul_assoc]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hu k,hv k,mul_zero,sub_zero]

private theorem null_has_neg {n r : ℕ} {x : Fin n→ℝ} {v : Fin n→ℝ}
    (hv : momentNull r x v) (N : ∃ i,v i≠0) : ∃ i,v i<0 := by
  by_contra! H
  obtain ⟨i,hi⟩ := N
  have lt := Finset.sum_lt_sum (s:=Finset.univ) (f:=fun _ : Fin n => (0:ℝ)) (g:=v)
    (fun j _ => H j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (H i) hi.symm⟩
  simp [nullSum hv] at lt

private theorem null_step {n r : ℕ} {x : Fin n→ℝ} {v : Fin n→ℝ} (hv : momentNull r x v)
    (N : ∃ i,v i≠0) (p : Law n) (z : ∀ i∉support p,v i=0) :
    ∃ (t : ℝ) (q : Law n), 0<t ∧ (∀ i,q.mass i=p.mass i+t*v i) ∧ SameMoments r x p q ∧
      (support q).card<(support p).card := by
  obtain ⟨i,hi⟩ := null_has_neg hv N
  obtain ⟨a,ha,least⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun j => v j<0)) (fun j => p.mass j/(-v j))
      ⟨i,by simp [hi]⟩
  let t := p.mass a/(-v a)
  have av : v a<0 := (Finset.mem_filter.mp ha).2
  have as : a∈support p := by
    by_contra h
    exact av.ne (z a h)
  have ht : 0<t := div_pos (Finset.mem_filter.mp as).2 (neg_pos.mpr av)
  let qf (i : Fin n) := p.mass i+t*v i
  have qn (i : Fin n) : 0≤qf i := by
    by_cases H : 0≤v i
    · exact add_nonneg (p.nonnegative i) (mul_nonneg ht.le H)
    · have D : 0< -v i := neg_pos.mpr (lt_of_not_ge H)
      have M := (le_div_iff₀ D).mp (least i (by simp [lt_of_not_ge H]))
      change t*(-v i)≤p.mass i at M
      dsimp [qf]
      linarith
  have qt : (∑ i,qf i)=1 := by
    simp only [qf,Finset.sum_add_distrib,← Finset.mul_sum,p.total,nullSum hv,mul_zero,add_zero]
  let q : Law n := ⟨qf,qn,qt⟩
  refine ⟨t,q,ht,fun _ => rfl,?_,?_⟩
  · intro k
    change _ = ∑ i,(p.mass i+t*v i)*x i^(k:ℕ)
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hv k,mul_zero,add_zero]
  · have sub : support q⊆(support p).erase a := by
      intro i hi
      have P : 0<qf i := (Finset.mem_filter.mp hi).2
      refine Finset.mem_erase.mpr ⟨?_,?_⟩
      · intro ne
        subst i
        have T : t*(-v a)=p.mass a := div_mul_cancel₀ _ (neg_pos.mpr av).ne'
        change 0<p.mass a+t*v a at P
        linarith
      · by_contra ns
        simp [qf,massZero p ns,z i ns] at P
    exact (Finset.card_le_card sub).trans_lt (Finset.card_erase_lt_of_mem as)

private theorem sparse_extreme {n r : ℕ} {x : Fin n→ℝ} (p : Law n) (j : Fin n) (up : Bool) :
    ∃ q : Law n, SameMoments r x p q ∧ (support q).card≤r+1 ∧
      (if up then p.mass j≤q.mass j else q.mass j≤p.mass j) := by
  classical
  generalize e : (support p).card=k
  induction k using Nat.strong_induction_on generalizing p with
  | h k ind =>
    by_cases small : (support p).card≤r+1
    · exact ⟨p,lawRefl p,small,by split <;> rfl⟩
    · obtain ⟨v,hv,vz,V⟩ := null_dep x (support p) (lt_of_not_ge small)
      let sign : ℝ := if up then 1 else -1
      let w (i : Fin n) := if 0≤sign*v j then v i else -v i
      have wn : momentNull r x w := by
        by_cases H : 0≤sign*v j
        · simpa [w,H] using hv
        · simpa [w,H] using null_neg hv
      have wz (i : Fin n) (h : i∉support p) : w i=0 := by simp [w,vz i h]
      have wa : ∃ i,w i≠0 := by
        obtain ⟨i,hi⟩ := V
        exact ⟨i,by by_cases H : 0≤sign*v j <;> simp [w,H,hi]⟩
      obtain ⟨t,q,ht,updt,pq,low⟩ := null_step wn wa p wz
      obtain ⟨s,qs,sc,how⟩ := ind (support q).card (by omega) q rfl
      have progress : 0≤sign*w j := by
        by_cases h : 0≤sign*v j
        · simpa [w,h] using h
        · simp [w,h,le_of_lt (lt_of_not_ge h)]
      refine ⟨s,lawTrans pq qs,sc,?_⟩
      cases up with
      | false =>
        have W : w j≤0 := by simpa [sign] using progress
        have h : q.mass j≤p.mass j := by rw [updt]; linarith [mul_nonpos_of_nonneg_of_nonpos ht.le W]
        exact how.trans h
      | true =>
        have W : 0≤w j := by simpa [sign] using progress
        have h : p.mass j≤q.mass j := by rw [updt]; linarith [mul_nonneg ht.le W]
        exact h.trans how

private theorem null_eval {n r : ℕ} {x : Fin n→ℝ} {v : Fin n→ℝ}
    (hv : momentNull r x v) (P : ℝ[X]) (hP : P.natDegree≤r) :
    (∑ i,v i*P.eval (x i))=0 := by
  have ev (y : ℝ) : P.eval y=∑ k∈Finset.range (r+1),P.coeff k*y^k := by
    have e := congrArg (Polynomial.eval y) (P.as_sum_range_C_mul_X_pow' (n:=r+1) (by omega))
    simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X] using e
  simp_rw [ev,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  calc
    (∑ i,v i*(P.coeff k*x i^k))=P.coeff k*(∑ i,v i*x i^k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by
      have H : (∑ i,v i*x i^k)=0 := hv ⟨k,Finset.mem_range.mp hk⟩
      rw [H,mul_zero]

private theorem small_null {n r : ℕ} {x : Fin n→ℝ} {v : Fin n→ℝ}
    (hx : Function.Injective x) (hv : momentNull r x v) (s : Finset (Fin n))
    (hs : s.card≤r+1) (hz : ∀ i∉s,v i=0) :
    v=0 := by
  classical
  funext i
  change v i=0
  by_cases hi : i∈s
  · let P : ℝ[X] := ∏ j∈s.erase i, (X-C (x j))
    have hP : P.natDegree≤r := by
      have le := Polynomial.natDegree_prod_le (s.erase i) (fun j => (X-C (x j) : ℝ[X]))
      rw [show (∑ j∈s.erase i,(X-C (x j) : ℝ[X]).natDegree)=(s.erase i).card by simp] at le
      have c := Finset.card_erase_of_mem hi
      change P.natDegree≤(s.erase i).card at le
      omega
    have h := null_eval hv P hP
    rw [Finset.sum_eq_single i] at h
    · refine (mul_eq_zero.mp h).resolve_right ?_
      simp only [P,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr
        (fun H => (Finset.mem_erase.mp hj).1 (hx H).symm))
    · intro j _ hj
      by_cases js : j∈s
      · have J : j∈s.erase i := Finset.mem_erase.mpr ⟨hj,js⟩
        have E : P.eval (x j)=0 := by
          simp only [P,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
          exact Finset.prod_eq_zero J (sub_self _)
        rw [E,mul_zero]
      · rw [hz j js,zero_mul]
    · simp
  · exact hz i hi

private theorem support_inter_bound {n r : ℕ} {x : Fin n→ℝ} {p q : Law n}
    (hx : Function.Injective x) (h : SameMoments r x p q) (distinct : p.mass≠q.mass)
    (hp : (support p).card≤r+1) (hq : (support q).card≤r+1) :
    (support p ∩ support q).card≤r := by
  by_contra! H
  let s := support p ∩ support q
  have H' : r+1≤s.card := H
  have sp : s=support p := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hp.trans H')
  have sq : s=support q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hq.trans H')
  have hnull := small_null hx (diffNull h) s (by rw [sp]; exact hp) (by
    intro i hi
    rw [massZero p (by rwa [sp] at hi),massZero q (by rwa [sq] at hi),sub_zero])
  apply distinct
  funext i
  have e : q.mass i-p.mass i=0 := congrFun hnull i
  linarith

private theorem massInter {n : ℕ} (p : Law n) (A : Finset (Fin n)) :
    eventMass p (A∩support p)=eventMass p A := by
  apply Finset.sum_subset Finset.inter_subset_left
  intro i hi h
  exact massZero p (fun hs => h (Finset.mem_inter.mpr ⟨hi,hs⟩))

private theorem segmentMass {n r : ℕ} {x : Fin n→ℝ} {p q s : Law n}
    (pq : SameMoments r x p q) (ps : SameMoments r x p s) (A : Finset (Fin n)) :
    joined (eventProbabilitySet r x p) (eventMass q A) (eventMass s A) := by
  let lo := eventMass q A
  let hi := eventMass s A
  have W : Convex ℝ (attainableEventMasses r x p A) := by
    intro a ha b hb α β hα hβ he
    have H : β=1-α := by linarith
    rw [H]
    exact attainableEventMasses_convex x p A ha hb α hα (by linarith)
  have w₁ : lo∈attainableEventMasses r x p A := ⟨q,pq,rfl⟩
  have w₂ : hi∈attainableEventMasses r x p A := ⟨s,ps,rfl⟩
  intro z hz
  change z∈Set.Icc (min lo hi) (max lo hi) at hz
  have h : z∈attainableEventMasses r x p A := by
    rcases le_total lo hi with le | le
    · simp only [min_eq_left le,max_eq_right le] at hz
      exact (convex_iff_ordConnected.mp W).out w₁ w₂ hz
    · simp only [min_eq_right le,max_eq_left le] at hz
      exact (convex_iff_ordConnected.mp W).out w₂ w₁ hz
  obtain ⟨p',hp',e⟩ := h
  exact ⟨p',hp',A,e⟩

private theorem joined_trans {S : Set ℝ} {a b c : ℝ} (ab : joined S a b) (bc : joined S b c) :
    joined S a c := by
  intro z hz
  have H : z∈Set.Icc (min a b) (max a b) ∨ z∈Set.Icc (min b c) (max b c) := by
    simp only [Set.mem_Icc,min_le_iff,le_max_iff] at hz ⊢
    rcases le_total z b with h | h <;> tauto
  exact H.elim (fun h => ab h) (fun h => bc h)

private theorem anchor_bound {n r : ℕ} {x : Fin n→ℝ} {p q s : Law n}
    (pq : SameMoments r x p q) (ps : SameMoments r x p s) :
    componentAtMost (eventProbabilitySet r x p) (2^(support q ∩ support s).card) := by
  classical
  let D := support q∩support s
  refine ⟨D.powerset.image (eventMass s),?_,?_,?_⟩
  · intro z hz
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨s,ps,A,rfl⟩
  · exact Finset.card_image_le.trans_eq (Finset.card_powerset D)
  · rintro z ⟨t,pt,A,rfl⟩
    let B := A∩support q
    let J := B∩support s
    have Jsub : J⊆D := by
      intro i hi
      obtain ⟨ib,is⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ib).2,is⟩
    refine ⟨eventMass s J,Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr Jsub),?_⟩
    have H := segmentMass pt pq A
    have G := segmentMass pq ps B
    rw [massInter q A] at G
    rw [massInter s B]
    exact joined_trans H G

private theorem sparse_anchor_bound {n r : ℕ} {x : Fin n→ℝ} {p : Law n}
    (hx : Function.Injective x) (nonunique : ∃ q : Law n, SameMoments r x p q ∧ p.mass≠q.mass) :
    componentAtMost (eventProbabilitySet r x p) (2^r) := by
  obtain ⟨q,pq,d⟩ := nonunique
  have H : ∃ j,p.mass j≠q.mass j := by contrapose! d; exact funext d
  obtain ⟨j,hj⟩ := H
  have get (low high : Law n) (pl : SameMoments r x p low) (ph : SameMoments r x p high)
      (h : low.mass j<high.mass j) : componentAtMost (eventProbabilitySet r x p) (2^r) := by
    obtain ⟨a,la,ac,al⟩ := sparse_extreme (r:=r) (x:=x) low j false
    obtain ⟨b,hb,bc,bl⟩ := sparse_extreme (r:=r) (x:=x) high j true
    have pa := lawTrans pl la
    have pb := lawTrans ph hb
    have ab : SameMoments r x a b := lawTrans (fun k => (pa k).symm) pb
    have ne : a.mass≠b.mass := by
      intro e
      have no := congrFun e j
      have A : a.mass j≤low.mass j := al
      have B : high.mass j≤b.mass j := bl
      linarith
    have card := support_inter_bound hx ab ne ac bc
    obtain ⟨A,H,C,P⟩ := anchor_bound pa pb
    exact ⟨A,H,C.trans (Nat.pow_le_pow_right (by decide) card),P⟩
  rcases lt_or_gt_of_ne hj with h | h
  · exact get p q (lawRefl p) pq h
  · exact get q p pq (lawRefl p) h

private def binaryCode {r : ℕ} (f : Fin r→Bool) : ℕ :=
  ∑ i, if f i then 2^i.val else 0

private theorem code_succ {r : ℕ} (f : Fin (r+1)→Bool) :
    binaryCode f=(if f 0 then 1 else 0)+2*binaryCode (fun i => f i.succ) := by
  simp only [binaryCode,Fin.sum_univ_succ,Fin.val_zero,pow_zero,Fin.val_succ,pow_succ']
  rw [Finset.mul_sum]
  simp only [mul_ite,mul_zero]

private theorem code_inj (r : ℕ) : Function.Injective (@binaryCode r) := by
  induction r with
  | zero => exact fun f g _ => funext fun i => Fin.elim0 i
  | succ r ih =>
    intro f g h
    rw [code_succ,code_succ] at h
    have first : f 0=g 0 := by
      cases ff : f 0 <;> cases gg : g 0 <;> simp [ff,gg] at h ⊢ <;> omega
    have rest : (fun i : Fin r => f i.succ) = fun i : Fin r => g i.succ :=
      ih (by rw [first] at h; omega)
    funext i
    exact Fin.cases first (fun j => congrFun rest j) i

private theorem mass_lin {r : ℕ} (x : Fin (r+2)→ℝ) (hx : Function.Injective x)
    (v : Fin (r+2)→ℝ) (hv : momentNull r x v) (a : Fin (r+2)) (va : v a≠0)
    {p q : Law (r+2)} (pq : SameMoments r x p q) :
    ∃ t : ℝ, ∀ i,q.mass i=p.mass i+t*v i := by
  let t := (q.mass a-p.mass a)/v a
  let u := fun i => (q.mass i-p.mass i)-t*v i
  have ua : u a=0 := by simp [u,t,div_mul_cancel₀ _ va]
  have h : u=0 := small_null hx (null_combo (diffNull pq) hv t) (Finset.univ.erase a)
    (by simp) (by
      intro i hi
      have E : i=a := by simpa using hi
      subst i
      exact ua)
  exact ⟨t,fun i => by have E : u i=0 := congrFun h i; dsimp [u] at E; linarith⟩

private theorem floor_gap {k l : ℕ} (W : ℝ) (w : 0<W) :
    ¬ |((k:ℝ)+1/2)/W-(l:ℝ)/W|<1/(4*W) := by
  intro h
  rw [← sub_div,abs_div,abs_of_pos w,show 1/(4*W)=(1/4)/W by ring] at h
  have A := abs_lt.mp ((div_lt_div_iff_of_pos_right w).mp h)
  rcases le_or_gt k l with H | H
  · rcases eq_or_lt_of_le H with E | E
    · subst l; linarith
    · have D : (k:ℝ)+1≤(l:ℝ) := by exact_mod_cast E
      linarith
  · have D : (l:ℝ)+1≤(k:ℝ) := by exact_mod_cast H
    linarith

private theorem sharp {r : ℕ} (hr : 0<r) (x : Fin (r+2)→ℝ) (hx : Function.Injective x) :
    ∃ p : Law (r+2), (∃ q : Law (r+2), SameMoments r x p q ∧ p.mass≠q.mass) ∧
      separatedComponents (eventProbabilitySet r x p) (2^r) := by
  classical
  obtain ⟨v,hv,_,V⟩ := null_dep (r:=r) x Finset.univ (by simp)
  obtain ⟨b,vb⟩ := null_has_neg hv V
  have neg_v : ∃ i,-v i≠0 := by obtain ⟨i,hi⟩ := V; exact ⟨i,neg_ne_zero.mpr hi⟩
  obtain ⟨a,va'⟩ := null_has_neg (null_neg hv) neg_v
  have va : 0<v a := by linarith
  have ne : a≠b := by intro h; rw [h] at va; linarith
  let I := (Finset.univ.erase a).erase b
  have Hcard : I.card=r := by
    have hb : b∈Finset.univ.erase a := by simp [ne.symm]
    simp [I,Finset.card_erase_of_mem hb]
  let e : Fin r ≃ I := (Fintype.equivFinOfCardEq (by simpa using Hcard)).symm
  let W : ℝ := ∑ j : Fin r, 2^j.val
  have w : 0<W := by
    let j : Fin r := ⟨0,hr⟩
    change 0<∑ j : Fin r,(2:ℝ)^j.val
    exact lt_of_lt_of_le (by positivity : 0<(2:ℝ)^j.val)
      (Finset.single_le_sum (f:=fun k : Fin r => (2:ℝ)^k.val) (fun k _ => by positivity) (Finset.mem_univ j))
  let R (i : Fin (r+2)) : ℝ := ∑ j : Fin r, if (e j).val=i then 2^j.val/W else 0
  have Rnon (i : Fin (r+2)) : 0≤R i := Finset.sum_nonneg fun j _ => by split <;> positivity
  have Rsum : (∑ i,R i)=1 := by
    simp only [R]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,← Finset.sum_div]
    change W/W=1
    exact div_self w.ne'
  have Rzero {i : Fin (r+2)} (hi : i∉I) : R i=0 := by
    unfold R
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    intro E
    apply hi
    rw [← E]
    exact (e j).property
  have Ra : R a=0 := Rzero (by simp [I])
  have Rb : R b=0 := Rzero (by simp [I])
  have Rpos (i : I) : 0<R i := by
    let j := e.symm i
    have eq : (e j).val=i.val := congrArg Subtype.val (e.apply_symm_apply i)
    have g : 0<(if (e j).val=i.val then 2^j.val/W else 0 : ℝ) := by simp [eq]; positivity
    exact g.trans_le (Finset.single_le_sum (f:=fun j => if (e j).val=i.val then (2:ℝ)^j.val/W else 0)
      (fun j _ => by split <;> positivity) (Finset.mem_univ j))
  let M := max (1/v a) (1/(-v b))
  have mp : 0<M := (by positivity : 0<1/v a).trans_le (le_max_left _ _)
  let L := ∑ i,|v i|
  have Ln : 0≤L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let T := 4+M*L
  have Tp : 0<T := by dsimp [T]; positivity
  let δ := 1/(4*W)
  have δp : 0<δ := by dsimp [δ]; positivity
  let ε := min (1/4 : ℝ) (δ/(T+1))
  have ep : 0<ε := lt_min (by norm_num) (div_pos δp (by positivity))
  have es : ε≤1/4 := min_le_left _ _
  have eT : ε*T<δ := by
    have H : ε*(T+1)≤δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  let atom (j i : Fin (r+2)) : ℝ := if j=i then 1 else 0
  have anon (j i : Fin (r+2)) : 0≤atom j i := by unfold atom; split <;> positivity
  have asum (j : Fin (r+2)) : (∑ i,atom j i)=1 := by simp [atom]
  let f (i : Fin (r+2)) := (1-2*ε)*R i + ε*atom a i + ε*atom b i
  have coeff : 0<1-2*ε := by linarith
  have fn (i : Fin (r+2)) : 0≤f i :=
    add_nonneg (add_nonneg (mul_nonneg coeff.le (Rnon i)) (mul_nonneg ep.le (anon a i)))
      (mul_nonneg ep.le (anon b i))
  have fs : (∑ i,f i)=1 := by
    simp only [f,Finset.sum_add_distrib,← Finset.mul_sum,Rsum,asum,mul_one]
    ring
  let p : Law (r+2) := ⟨f,fn,fs⟩
  have fa : p.mass a=ε := by simp [p,f,atom,Ra,ne.symm]
  have fb : p.mass b=ε := by simp [p,f,atom,Rb,ne]
  have positive (i : Fin (r+2)) : 0<p.mass i := by
    by_cases A : i=a
    · rw [A,fa]; exact ep
    by_cases B : i=b
    · rw [B,fb]; exact ep
    have H : i∈I := by simp [I,A,B]
    have pos := Rpos ⟨i,H⟩
    change 0<f i
    exact lt_of_lt_of_le (mul_pos coeff pos) (by
      dsimp [f]; linarith [mul_nonneg ep.le (anon a i),mul_nonneg ep.le (anon b i)])
  obtain ⟨t',q,ht',upd,pq,_⟩ := null_step hv V p
    (by intro i hi; exact (hi (by simp [support,positive i])).elim)
  have pneq : p.mass≠q.mass := by
    intro E
    have H := congrFun E a
    rw [upd] at H
    linarith [mul_pos ht' va]
  have closeMass (z : Law (r+2)) (pz : SameMoments r x p z) :
      (∑ i,|z.mass i-R i|) < δ := by
    obtain ⟨t,ht⟩ := mass_lin x hx v hv a va.ne' pz
    have tbd : |t|≤ε*M := by
      by_cases ht0 : 0≤t
      · rw [abs_of_nonneg ht0]
        have J := z.nonnegative b
        rw [ht,fb] at J
        have K : t≤ε/(-v b) := (le_div_iff₀ (neg_pos.mpr vb)).mpr (by linarith)
        rw [div_eq_mul_inv,← one_div] at K
        exact K.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ep.le)
      · rw [abs_of_neg (lt_of_not_ge ht0)]
        have J := z.nonnegative a
        rw [ht,fa] at J
        have K : -t≤ε/v a := (le_div_iff₀ va).mpr (by linarith)
        rw [div_eq_mul_inv,← one_div] at K
        exact K.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ep.le)
    have term (i : Fin (r+2)) :
        |z.mass i-R i|≤ε*M*|v i|+2*ε*R i+ε*atom a i+ε*atom b i := by
      rw [ht]
      change |f i+t*v i-R i|≤_
      have H : f i+t*v i-R i=(-((2*ε)*R i)+t*v i)+ε*atom a i+ε*atom b i := by
        unfold f; ring
      rw [H]
      calc
        _ ≤ |(-((2*ε)*R i)+t*v i)+ε*atom a i|+|ε*atom b i| := abs_add_le _ _
        _ ≤ (|-((2*ε)*R i)+t*v i|+|ε*atom a i|)+|ε*atom b i| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((|-((2*ε)*R i)|+|t*v i|)+|ε*atom a i|)+|ε*atom b i| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ _ := by
          rw [abs_neg,abs_mul t,abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) ep.le) (Rnon i)),
            abs_of_nonneg (mul_nonneg ep.le (anon a i)),abs_of_nonneg (mul_nonneg ep.le (anon b i))]
          linarith [mul_le_mul_of_nonneg_right tbd (abs_nonneg (v i))]
    calc
      _ ≤ (∑ i,(ε*M*|v i|+2*ε*R i+ε*atom a i+ε*atom b i)) := Finset.sum_le_sum (fun i _ => term i)
      _ = ε*T := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,Rsum,asum,L,T]; ring
      _ < δ := eT
  let tag (A : Finset (Fin (r+2))) (j : Fin r) : Bool := decide ((e j).val∈A)
  have refEvent (A : Finset (Fin (r+2))) :
      (∑ i∈A,R i) = (binaryCode (tag A):ℝ)/W := by
    simp only [R]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,binaryCode,Nat.cast_sum,Nat.cast_ite,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_zero,tag,ite_div,zero_div,decide_eq_true_eq,Finset.sum_div]
  have eventClose (z : Law (r+2)) (pz : SameMoments r x p z) (A : Finset (Fin (r+2))) :
      |eventMass z A-(binaryCode (tag A):ℝ)/W|<δ := by
    rw [← refEvent A,eventMass,← Finset.sum_sub_distrib]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _ => abs_nonneg _))).trans_lt
        (closeMass z pz)
  let base (g : Fin r→Bool) : Finset (Fin (r+2)) :=
    (Finset.univ.filter (fun j => g j=true)).image (fun j => (e j).val)
  have Btag (g : Fin r→Bool) : tag (base g)=g := by
    funext i
    apply Bool.eq_iff_iff.mpr
    change (decide ((e i).val∈base g)=true) ↔ g i=true
    simp only [decide_eq_true_eq,base,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,jt,jj⟩
      exact (e.injective (Subtype.ext jj)) ▸ jt
    · intro H
      exact ⟨i,H,rfl⟩
  have atag (A : Finset (Fin (r+2))) : tag (insert a A)=tag A := by
    funext j
    have ne : (e j).val≠a := (Finset.mem_erase.mp (Finset.mem_erase.mp (e j).property).2).1
    simp [tag,ne]
  have notin (g : Fin r→Bool) : a∉base g := by
    intro H
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp H
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (e j).property).2).1 hj
  let event (g : Fin r→Bool) :=
    if (∑ i∈base g,v i)=0 then insert a (base g) else base g
  have Etag (g : Fin r→Bool) : tag (event g)=g := by
    unfold event
    split <;> simp [atag,Btag]
  have Eslope (g : Fin r→Bool) : (∑ i∈event g,v i)≠0 := by
    by_cases H : (∑ i∈base g,v i)=0
    · simp only [event,H,if_true,Finset.sum_insert (notin g),add_zero]
      exact va.ne'
    · simpa [event,H] using H
  let z (g : Fin r→Bool) := eventMass p (event g)
  have cl (g : Fin r→Bool) : |z g-(binaryCode g:ℝ)/W|<δ := by
    simpa only [z,Etag] using eventClose p (lawRefl p) (event g)
  have midNot (k : ℕ) : ((k:ℝ)+1/2)/W∉eventProbabilitySet r x p := by
    rintro ⟨P,pp,A,equal⟩
    have h := eventClose P pp A
    rw [equal] at h
    exact floor_gap W w h
  have between (g h : Fin r→Bool) (order : binaryCode g<binaryCode h) :
      z g < ((binaryCode g:ℝ)+1/2)/W ∧ ((binaryCode g:ℝ)+1/2)/W < z h := by
    have Lg := (abs_lt.mp (cl g)).2
    have Uh := (abs_lt.mp (cl h)).1
    have D : (binaryCode g:ℝ)+1≤(binaryCode h:ℝ) := by exact_mod_cast order
    apply And.intro
    · have H : (binaryCode g:ℝ)/W+δ < ((binaryCode g:ℝ)+1/2)/W := by
        dsimp [δ]
        rw [show 1/(4*W)=(1/4)/W by ring,← add_div]
        exact (div_lt_div_iff_of_pos_right w).mpr (by linarith)
      linarith
    · have H : ((binaryCode g:ℝ)+1/2)/W < (binaryCode h:ℝ)/W-δ := by
        dsimp [δ]
        rw [show 1/(4*W)=(1/4)/W by ring,← sub_div]
        exact (div_lt_div_iff_of_pos_right w).mpr (by linarith)
      linarith
  have zj : Function.Injective z := by
    intro g h eq
    by_contra H
    rcases lt_or_gt_of_ne (fun ex => H (code_inj r ex)) with order | order
    · have B := between g h order
      linarith [B.1,B.2]
    · have B := between h g order
      linarith [B.1,B.2]
  let A := Finset.univ.image z
  refine ⟨p,⟨q,pq,pneq⟩,A,?_,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ zj,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  · intro a ha
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨p,lawRefl p,event g,rfl⟩
  · intro lo hlo hi hhi ne J
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hlo
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hhi
    have different : binaryCode g≠binaryCode h := fun ex => ne (congrArg z (code_inj r ex))
    rcases lt_or_gt_of_ne different with order | order
    · have B := between g h order
      exact midNot _ (J ⟨(min_le_left _ _).trans B.1.le,B.2.le.trans (le_max_right _ _)⟩)
    · have B := between h g order
      exact midNot _ (J ⟨(min_le_right _ _).trans B.1.le,B.2.le.trans (le_max_left _ _)⟩)
  · intro a ha
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp ha
    refine ⟨eventMass q (event g),?_,segmentMass (lawRefl p) pq (event g)⟩
    have D : eventMass q (event g)=z g+t'*(∑ i∈event g,v i) := by
      simp only [eventMass,z,upd,Finset.sum_add_distrib,← Finset.mul_sum]
    intro E
    have h := mul_ne_zero ht'.ne' (Eslope g)
    exact h (by linarith)

end MomentClusters

open MomentClusters

theorem solution :
    (∀ {n r : ℕ} (x : Fin n→ℝ) (p : Law n), Function.Injective x →
        (∃ q : Law n, SameMoments r x p q ∧ p.mass≠q.mass) →
        componentAtMost (eventProbabilitySet r x p) (2^r)) ∧
    (∀ {r : ℕ} (x : Fin (r+2)→ℝ), 0<r → Function.Injective x →
        ∃ p : Law (r+2), (∃ q : Law (r+2), SameMoments r x p q ∧ p.mass≠q.mass) ∧
        componentAtMost (eventProbabilitySet r x p) (2^r) ∧
        separatedComponents (eventProbabilitySet r x p) (2^r)) := by
  refine ⟨fun _ _ h H => sparse_anchor_bound h H,?_⟩
  intro r x rpos hx
  obtain ⟨p,hP,sep⟩ := sharp rpos x hx
  exact ⟨p,hP,sparse_anchor_bound hx hP,sep⟩
