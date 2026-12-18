-- Prove2me | solution 2 for MetricTSP.four_thirds_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:00:10.083568+00:00
-- url     : https://prove2.me/submissions/d78e22fc-a03c-4d1c-b0e8-f81ecb08bc57
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Theorems.hex_a0.hex_76.Thm_MetricTSP_bounded_integer_subtour
open MetricTSP Matrix Finset
noncomputable section
namespace Grid
variable {E : Type} [Fintype E] [DecidableEq E]

abbrev Row (E : Type) := (E → ℤ) × ℤ
def lin (a : E → ℤ) (x : E → ℝ) := (fun i => (a i : ℝ)) ⬝ᵥ x
def sat (s : Finset (Row E)) (x : E → ℝ) := ∀ r ∈ s, lin r.1 x ≤ r.2
def tight (s : Finset (Row E)) (x : E → ℝ) := s.filter fun r => lin r.1 x = r.2
def box (x : E → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
omit [DecidableEq E] in
lemma step (s : Finset (Row E)) (bd : ∀ x, sat s x → box x) (x d : E → ℝ)
    (hx : sat s x) (hd : d ≠ 0) (hz : ∀ r ∈ tight s x, lin r.1 d = 0) :
    ∃ t : ℝ, 0 < t ∧ sat s (x+t • d) ∧ tight s x ⊂ tight s (x+t • d) := by
  have move (r : Row E) (t : ℝ) : lin r.1 (x+t • d) = lin r.1 x + t * lin r.1 d := by
    simp [lin,dotProduct_add,dotProduct_smul]
  let p := s.filter fun r => 0 < lin r.1 d
  have hp : p.Nonempty := by
    by_contra hn
    have all (t : ℝ) (ht : 0 ≤ t) := bd (x+t • d) (by
      intro r hr
      rw [move]
      have h : lin r.1 d ≤ 0 := le_of_not_gt fun h => hn ⟨r,mem_filter.mpr ⟨hr,h⟩⟩
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht h)).trans (hx r hr))
    apply hd
    funext i
    change d i = 0
    rcases lt_trichotomy (d i) 0 with h|h|h
    · have b := (all (2 / (-d i)) (by have := neg_pos.mpr h; positivity) i).1
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at b
      rw [div_neg,neg_mul,div_mul_cancel₀ _ h.ne] at b
      linarith [(bd x hx i).2]
    · exact h
    have b := (all (2 / d i) (by positivity) i).2
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at b
    rw [div_mul_cancel₀ _ h.ne'] at b
    linarith [(bd x hx i).1]
  let f := fun r : Row E => ((r.2 : ℝ) - lin r.1 x) / lin r.1 d
  obtain ⟨a,ha,hmin⟩ := p.exists_min_image f hp
  obtain ⟨ha,hpos⟩ := mem_filter.mp ha
  have hna : a ∉ tight s x := fun h => hpos.ne' (hz a h)
  have ht : 0 < f a := div_pos (sub_pos.mpr ((hx a ha).lt_of_ne
    (fun e => hna (mem_filter.mpr ⟨ha,e⟩)))) hpos
  refine ⟨f a,ht,?_,?_,?_⟩
  · intro r hr
    rw [move]
    by_cases h : 0 < lin r.1 d
    · have hle := (le_div_iff₀ h).mp (hmin r (mem_filter.mpr ⟨hr,h⟩))
      linarith
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h))).trans (hx r hr)
  · intro r hr
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,by rw [move,hz r hr,mul_zero,add_zero,(mem_filter.mp hr).2]⟩
  intro h
  apply hna
  apply h
  apply mem_filter.mpr
  refine ⟨ha,?_⟩
  rw [move,show f a * lin a.1 d = _ from div_mul_cancel₀ _ hpos.ne']
  ring

omit [DecidableEq E] in
lemma extreme (s : Finset (Row E)) (bd : ∀ x, sat s x → box x) (x w : E → ℝ) (hx : sat s x) :
    ∃ y, sat s y ∧ w ⬝ᵥ y ≤ w ⬝ᵥ x ∧
      ∀ d : E → ℝ, (∀ r ∈ tight s y, lin r.1 d = 0) → d=0 := by
  classical
  let good := fun t : Finset (Row E) => ∃ y, sat s y ∧ w ⬝ᵥ y ≤ w ⬝ᵥ x ∧ tight s y = t
  have hn : (s.powerset.filter good).Nonempty :=
    ⟨tight s x,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),x,hx,le_rfl,rfl⟩⟩
  obtain ⟨t,ht,hmax⟩ := (s.powerset.filter good).exists_max_image Finset.card hn
  obtain ⟨y,hy,hw,rfl⟩ := (mem_filter.mp ht).2
  refine ⟨y,hy,hw,?_⟩
  intro d hz
  by_contra hd
  have bad (v : E → ℝ) (hv : v ≠ 0) (he : ∀ r ∈ tight s y, lin r.1 v = 0)
      (h : w ⬝ᵥ v ≤ 0) : False := by
    obtain ⟨a,ha,hf,hl⟩ := step s bd y v hy hv he
    refine (not_lt.mpr (hmax (tight s (y+a • v)) (mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _),_,hf,?_,rfl⟩))) (card_lt_card hl)
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le h)).trans hw
  rcases le_total (w ⬝ᵥ d) 0 with h|h
  · exact bad d hd hz h
  apply bad (-d) (neg_ne_zero.mpr hd)
  · intro r hr
    simpa [lin] using hz r hr
  simpa [dotProduct_neg] using h

lemma rows (t : Finset (Row E)) (h : ∀ d : E → ℝ, (∀ r ∈ t, lin r.1 d = 0) → d=0) :
    ∃ f : E → ↥t, (Matrix.of (fun i j => ((f i).val.1 j : ℝ))).det ≠ 0 := by
  classical
  let A : Matrix (↥t) E ℝ := Matrix.of fun i j => (i.val.1 j : ℝ)
  have hi : Function.Injective A.mulVec := by
    intro u v he
    apply sub_eq_zero.mp
    apply h
    intro r hr
    have hh : A *ᵥ (u-v) = 0 := by rw [mulVec_sub,he,sub_self]
    exact congrFun hh ⟨r,hr⟩
  obtain ⟨b,hb,hspan,hind⟩ := exists_linearIndependent ℝ (Set.range A.row)
  let : Fintype b := (Set.finite_range A.row |>.subset hb).fintype
  have card : Fintype.card b = Fintype.card E := by
    rw [← finrank_span_eq_card hind,Subtype.range_coe,hspan,← Matrix.rank_eq_finrank_span_row,
      ← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_row,Matrix.row_transpose]
    exact finrank_span_eq_card (Matrix.mulVec_injective_iff.mp hi)
  let e := (Fintype.equivOfCardEq card).symm
  choose f hf using fun i : E => hb (e i).property
  refine ⟨f,?_⟩
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  rw [Matrix.vecMul_eq_sum] at hz
  apply hv
  funext i
  have hv' : ∑ j, v j • (e j).val = 0 := by
    simp_rw [← hf]
    exact hz
  exact Fintype.linearIndependent_iff.mp (hind.comp e e.injective) v hv' i

def Poly (p : (E → ℝ) → Prop) := ∃ s : Finset (Row E),
  (∀ r ∈ s, ∀ i, |r.1 i| ≤ 1) ∧ ∀ x, p x ↔ sat s x

lemma discrete {p : (E → ℝ) → Prop} (hp : Poly p) (hb : ∀ x, p x → box x)
    (x w : E → ℝ) (hx : p x) :
    ∃ (y : E → ℝ) (d : ℕ) (z : E → ℕ), p y ∧ w ⬝ᵥ y ≤ w ⬝ᵥ x ∧
    0 < d ∧ d ≤ (Fintype.card E).factorial ∧ (∀ i, z i ≤ d) ∧ ∀ i, (z i : ℝ) = d*y i := by
  obtain ⟨s,hs,he⟩ := hp
  obtain ⟨y,hy,hw,hh⟩ := extreme s (fun u hu => hb u ((he u).mpr hu)) x w ((he x).mp hx)
  obtain ⟨f,hf⟩ := rows _ hh
  let A : Matrix E E ℤ := Matrix.of fun i j => (f i).val.1 j
  let b := fun i => (f i).val.2
  have hdet : (A.det : ℝ) ≠ 0 := by rw [Int.cast_det]; exact hf
  have bound : |A.det| ≤ ((Fintype.card E).factorial : ℤ) := by
    rw [Matrix.det_apply]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    trans ∑ _ : Equiv.Perm E, (1:ℤ)
    · apply sum_le_sum
      intro σ _
      have hm : |∏ i, A (σ i) i| ≤ 1 := by
        rw [Finset.abs_prod]
        simpa using (Finset.prod_le_prod (fun i _ => abs_nonneg (A (σ i) i))
          (fun i _ => hs _ (mem_filter.mp (f (σ i)).property).1 i) :
          (∏ i, |A (σ i) i|) ≤ ∏ _ : E, (1:ℤ))
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using hm
    simp [Fintype.card_perm]
  let g := fun z : ℤ => (z:ℝ)
  have ha : A.map g *ᵥ y = g ∘ b := funext fun i => (mem_filter.mp (f i).property).2
  have hm : A.adjugate.map g * A.map g = (A.det : ℝ) • (1 : Matrix E E ℝ) := by
    rw [show A.adjugate.map g * A.map g = (A.adjugate * A).map g by
      ext i j; simp [Matrix.mul_apply,g], Matrix.adjugate_mul]
    ext i j
    rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply]
    simp [g,Matrix.one_apply,smul_eq_mul]
  have hz : g ∘ (A.adjugate *ᵥ b) = (A.det:ℝ) • y := calc
    _ = A.adjugate.map g *ᵥ (g ∘ b) := by ext; simp [g,mulVec,dotProduct]
    _ = _ := by rw [← ha,mulVec_mulVec,hm,smul_mulVec,one_mulVec]
  let d := A.det.natAbs
  let z := fun i => ((A.adjugate *ᵥ b) i).natAbs
  have by' := hb y ((he y).mpr hy)
  have hz' (i : E) : (z i : ℝ) = d*y i := by
    have h : (((A.adjugate *ᵥ b) i):ℝ) = A.det * y i := congrFun hz i
    simp [z,d,h,abs_mul,abs_of_nonneg (by' i).1]
  refine ⟨y,d,z,(he y).mpr hy,hw,Int.natAbs_pos.mpr (by exact_mod_cast hdet),?_,?_,hz'⟩
  · rw [← Int.natCast_natAbs] at bound
    exact_mod_cast bound
  intro i
  have h : (z i : ℝ) ≤ d := by rw [hz']; exact mul_le_of_le_one_right (by positivity) (by' i).2
  exact_mod_cast h

variable {p q : (E → ℝ) → Prop}
omit [DecidableEq E] in
lemma Poly.both (h : Poly p) (k : Poly q) : Poly fun x => p x ∧ q x := by
  classical
  obtain ⟨s,a,b⟩ := h
  obtain ⟨t,c,d⟩ := k
  refine ⟨s ∪ t,fun r hr => (mem_union.mp hr).elim (a r) (c r),?_⟩
  intro x
  simp only [b,d,sat,mem_union]
  grind

omit [DecidableEq E] in
lemma Poly.all {I : Type} [Fintype I] {P : I → (E → ℝ) → Prop}
    (h : ∀ i, Poly (P i)) : Poly fun x => ∀ i, P i x := by
  classical
  unfold Poly at h
  choose s a b using h
  refine ⟨univ.biUnion s,?_,?_⟩
  · intro r hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact a i r hi
  intro x
  simp only [b,sat,mem_biUnion,mem_univ,true_and]
  exact ⟨fun h r hr => hr.elim fun i hi => h i r hi,fun h i r hr => h r ⟨i,hr⟩⟩

omit [DecidableEq E] in
lemma lower (a : E → ℤ) (b : ℤ) (ha : ∀ i, |a i| ≤ 1)
    (h : ∀ x, p x ↔ lin a x ≤ b) : Poly p := by
  refine ⟨{(a,b)},by simpa using ha,fun x => by simpa [sat] using h x⟩

omit [DecidableEq E] in
lemma equal (a : E → ℤ) (b : ℤ) (ha : ∀ i, |a i| ≤ 1)
    (h : ∀ x, p x ↔ lin a x = b) : Poly p := by
  classical
  refine ⟨{(a,b),(-a,-b)},by simp [ha],?_⟩
  intro x
  rw [h]
  have hn : lin (-a) x = -lin a x := by simp [lin,dotProduct]
  unfold sat
  rw [Finset.forall_mem_insert]
  simp only [mem_singleton,forall_eq,hn,Int.cast_neg,neg_le_neg_iff]
  exact le_antisymm_iff

def unit (e : E) : E → ℤ := fun i => if i=e then 1 else 0
@[simp] lemma lu (e : E) (x : E → ℝ) : lin (unit e) x = x e := by
  simp [lin,unit,dotProduct]
omit [DecidableEq E] in
@[simp] lemma ln (a : E → ℤ) (x : E → ℝ) : lin (-a) x = -lin a x := by simp [lin,dotProduct]
omit [DecidableEq E] in
@[simp] lemma ls (a b : E → ℤ) (x : E → ℝ) : lin (a-b) x = lin a x - lin b x := by
  simp [lin,dotProduct,sub_mul,sum_sub_distrib]

lemma nonneg (e : E) : Poly fun x => 0 ≤ x e :=
  lower (-unit e) 0 (by intro i; simp [unit]; split <;> simp) (by simp)
lemma upper (e : E) : Poly fun x => x e ≤ 1 :=
  lower (unit e) 1 (by intro i; simp [unit]; split <;> simp) (by simp)

abbrev Edge (n : ℕ) := Fin n × Fin n
variable {n : ℕ}
def mat (x : Edge n → ℝ) (i j : Fin n) := x (i,j)

lemma symP : Poly (fun x : Edge n → ℝ => ∀ i j, mat x i j = mat x j i) := by
  apply Poly.all
  intro i
  apply Poly.all
  intro j
  apply equal (unit (i,j) - unit (j,i)) 0
  · intro e
    simp only [Pi.sub_apply,unit,abs_le]
    split_ifs <;> decide
  simp [mat,sub_eq_zero]

lemma diagP : Poly (fun x : Edge n → ℝ => ∀ i, mat x i i = 0) := by
  apply Poly.all
  intro i
  exact equal (unit (i,i)) 0 (by intro e; simp [unit]; split <;> simp) (by simp [mat])

lemma metricP : Poly (fun x : Edge n → ℝ => IsMetricCost (mat x) ∧ box x ∧
    ∀ π, 1 ≤ tourCost (mat x) π) := by
  refine Poly.both (symP.both (diagP.both ?_)) (Poly.both ?_ ?_)
  · apply Poly.all
    intro i
    apply Poly.all
    intro j
    apply Poly.all
    intro k
    apply lower (unit (i,k) - unit (i,j) - unit (j,k)) 0
    · rintro ⟨u,v⟩
      simp only [Pi.sub_apply,unit,Prod.mk.injEq,abs_le]
      split_ifs <;> grind
    intro x
    simp only [ls,lu,Int.cast_zero,mat]
    constructor <;> intro h <;> linarith
  · exact Poly.all fun e => (nonneg e).both (upper e)
  apply Poly.all
  intro π
  let a := fun e : Edge n => if e.2 = π (finRotate n (π.symm e.1)) then (1:ℤ) else 0
  apply lower (-a) (-1) (by intro e; simp [a]; split <;> simp)
  intro x
  have he : lin a x = tourCost (mat x) π := by
    simp only [lin,a,dotProduct,Fintype.sum_prod_type,tourCost,mat,apply_ite Int.cast,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    rw [← Equiv.sum_comp π (fun i => x (i,π (finRotate n (π.symm i))))]
    simp
  simp [he]

lemma hkP : Poly (fun x : Edge n → ℝ => IsHeldKarp (mat x)) := by
  refine symP.both (diagP.both (Poly.both ?_ (Poly.both ?_ (Poly.both ?_ ?_))))
  · exact Poly.all fun i => Poly.all fun j => nonneg (i,j)
  · exact Poly.all fun i => Poly.all fun j => upper (i,j)
  · apply Poly.all
    intro i
    let a := fun e : Edge n => if e.1 = i then (1:ℤ) else 0
    apply equal a 2 (by intro e; simp [a]; split <;> simp)
    intro x
    simp only [mat,lin,a,dotProduct,Fintype.sum_prod_type,apply_ite Int.cast,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,Int.cast_ofNat]
    rw [sum_comm (f := fun u v => if u = i then x (u,v) else 0)]
    simp
  apply Poly.all
  intro S
  by_cases h : S.Nonempty ∧ S ≠ univ
  · let a := fun e : Edge n => if e.1 ∈ S then (if e.2 ∈ Sᶜ then (1:ℤ) else 0) else 0
    apply lower (-a) (-2) (by intro e; simp [a]; split_ifs <;> simp)
    intro x
    have he : lin a x = ∑ i ∈ S, ∑ j ∈ Sᶜ, mat x i j := by
      simp only [mat,lin,a,dotProduct,Fintype.sum_prod_type,apply_ite Int.cast,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,sum_ite_irrel,sum_const_zero]
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [he,h.1,h.2]
  exact ⟨∅,by simp,fun x => by simp [sat]; tauto⟩

lemma normalized (hn : 3 ≤ n) (c x : Edge n → ℝ)
    (hc : IsMetricCost (mat c) ∧ box c ∧ ∀ π, 1 ≤ tourCost (mat c) π)
    (hx : IsHeldKarp (mat x)) : 3 ≤ 2 * (c ⬝ᵥ x) := by
  obtain ⟨y,d,X,hy,hxy,hd,hdb,hX,ex⟩ := discrete hkP
    (fun _ h ⟨i,j⟩ => ⟨h.2.2.1 i j,h.2.2.2.1 i j⟩) x c hx
  obtain ⟨a,p,C,⟨ha,_,ht⟩,hca,hp,hpb,hC,ec⟩ := discrete metricP (fun _ h => h.2.1) c y hc
  simp only [Edge,Fintype.card_prod,Fintype.card_fin] at hpb hdb
  have key : 3*p*d ≤ 2*∑ i, ∑ j, C (i,j) * X (i,j) := by
    apply bounded_integer_subtour n hn p d hp hd hpb hdb (fun i j => C (i,j)) (fun i j => X (i,j))
    · refine ⟨fun i j => hC _,?_,?_,?_⟩
      · intro i j
        apply (Nat.cast_injective (R := ℝ))
        rw [ec,ec,show a (i,j) = a (j,i) from ha.1 i j]
      · intro i
        apply (Nat.cast_injective (R := ℝ))
        rw [ec,show a (i,i) = 0 from ha.2.1 i,mul_zero,Nat.cast_zero]
      intro i j k
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_add,ec,ec,ec,← mul_add]
      exact mul_le_mul_of_nonneg_left (ha.2.2 i j k) (by positivity)
    · intro π
      apply (Nat.cast_le (α := ℝ)).mp
      simp only [Nat.cast_sum,ec,← mul_sum]
      exact le_mul_of_one_le_right (by positivity) (ht π)
    refine ⟨fun i j => hX _,?_,?_,?_,?_⟩
    · intro i j
      apply (Nat.cast_injective (R := ℝ))
      rw [ex,ex,show y (i,j) = y (j,i) from hy.1 i j]
    · intro i
      apply (Nat.cast_injective (R := ℝ))
      rw [ex,show y (i,i) = 0 from hy.2.1 i,mul_zero,Nat.cast_zero]
    · intro i
      apply (Nat.cast_injective (R := ℝ))
      simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,ex,← mul_sum]
      rw [show ∑ j, y (i,j) = 2 from hy.2.2.2.2.1 i,mul_comm]
    intro S hS hN
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,ex,← mul_sum]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hy.2.2.2.2.2 S hS hN) (by positivity)
  have kr := (Nat.cast_le (α := ℝ)).mpr key
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,ec,ex] at kr
  have he : (∑ i, ∑ j, ↑p * a (i,j) * (↑d * y (i,j))) = (p:ℝ)*d*(a ⬝ᵥ y) := by
    simp only [dotProduct,Edge,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [he] at kr
  have h : 3 ≤ 2*(a ⬝ᵥ y) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < p*d by positivity)
    linarith
  rw [dotProduct_comm y a,dotProduct_comm y c] at hca
  linarith

lemma feasible (hn : 3 ≤ n) : ∃ x : Fin n → Fin n → ℝ, IsHeldKarp x := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0:ℝ) < n-1 := by linarith
  let r := 2/((n:ℝ)-1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : ((n:ℝ)-1)*r = 2 := mul_div_cancel₀ _ hd.ne'
  refine ⟨fun i j => if i=j then 0 else r,?_,?_,?_,?_,?_,?_⟩
  · intro i j; simp [eq_comm]
  · simp
  · intro i j; dsimp only; split <;> first | assumption | simp
  · intro i j; dsimp only; split <;> first | assumption | norm_num
  · intro i
    have hh (j : Fin n) : (if i=j then 0 else r) = r - (if i=j then r else 0) := by
      split <;> simp
    simp_rw [hh]
    simp [sum_sub_distrib]
    linarith
  intro S hs ht
  have k : 1 ≤ S.card := hs.card_pos
  have l : S.card < n := by
    simpa using card_lt_card (ssubset_univ_iff.mpr ht)
  have hsum : (∑ i ∈ S, ∑ j ∈ Sᶜ, if i=j then (0:ℝ) else r) =
      ∑ _i ∈ S, ∑ _j ∈ Sᶜ, r := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => if_neg ?_
    rintro rfl
    exact mem_compl.mp hj hi
  rw [hsum]
  simp only [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub
    (show S.card ≤ n by simpa using card_le_univ S),← mul_assoc]
  rw [← he]
  apply mul_le_mul_of_nonneg_right _ hr
  have h1 : (1:ℝ) ≤ S.card := by exact_mod_cast k
  have h2 : (S.card:ℝ)+1 ≤ n := by
    exact_mod_cast (show S.card+1 ≤ n by simpa using l)
  nlinarith

lemma cap {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b+c) :
    min a 1 ≤ min b 1 + min c 1 := by
  have h1 := min_le_left a (1:ℝ)
  have h2 := min_le_right a (1:ℝ)
  rcases le_total b 1 with u|u <;> rcases le_total c 1 with v|v <;>
    simp only [min_def] at * <;> split_ifs <;> linarith

end Grid
open Grid

theorem solution (n : ℕ) (hn : 3 ≤ n)
    (c : Fin n → Fin n → ℝ) (hc : IsMetricCost c) :
    tspOpt c ≤ 4 / 3 * hkValue c := by
  have nz (i j : Fin n) : 0 ≤ c i j := by
    have h := hc.2.2 i j i
    rw [hc.2.1 i,hc.1 j i] at h
    linarith
  have tour (π : Equiv.Perm (Fin n)) : tspOpt c ≤ tourCost c π := by
    apply csInf_le _ (show tourCost c π ∈ {t : ℝ | ∃ σ, t = tourCost c σ} from ⟨π,rfl⟩)
    refine ⟨0,?_⟩
    rintro _ ⟨σ,rfl⟩
    exact sum_nonneg fun i _ => nz _ _
  obtain ⟨u,hu⟩ := feasible hn
  have four : (0:ℝ) < 4/3 := by norm_num
  apply (div_le_iff₀' four).mp
  unfold hkValue
  apply le_csInf
  · exact ⟨_,u,hu,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  apply (div_le_iff₀' four).mpr
  by_cases h : 0 < tspOpt c
  swap
  · exact (le_of_not_gt h).trans (mul_nonneg four.le (mul_nonneg (by norm_num)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (nz i j) (hx.2.2.1 i j))))
  let a := fun e : Edge n => min (c e.1 e.2 / tspOpt c) 1
  have an (i j : Fin n) : 0 ≤ a (i,j) := le_min (div_nonneg (nz i j) h.le) zero_le_one
  have am : IsMetricCost (mat a) := by
    refine ⟨fun i j => by simp [mat,a,hc.1 i j],fun i => by simp [mat,a,hc.2.1],?_⟩
    intro i j k
    apply cap (div_nonneg (nz i j) h.le) (div_nonneg (nz j k) h.le)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hc.2.2 i j k) h.le
  have atour (π : Equiv.Perm (Fin n)) : 1 ≤ tourCost (mat a) π := by
    by_cases big : ∃ i, 1 ≤ c (π i) (π (finRotate n i)) / tspOpt c
    · obtain ⟨i,hi⟩ := big
      have hi' : 1 ≤ a (π i,π (finRotate n i)) := le_min hi le_rfl
      exact hi'.trans (single_le_sum (f := fun k => a (π k,π (finRotate n k)))
        (fun k _ => an _ _) (mem_univ i))
    push Not at big
    unfold tourCost mat a
    simp only [min_eq_left (big _).le,← sum_div]
    exact (one_le_div h).mpr (tour π)
  have k := normalized hn a (fun e => x e.1 e.2)
    ⟨am,fun ⟨i,j⟩ => ⟨an i j,min_le_right _ _⟩,atour⟩ hx
  simp only [dotProduct,Edge,Fintype.sum_prod_type] at k
  have cmp : (∑ i, ∑ j, a (i,j)*x i j) ≤ (∑ i, ∑ j, c i j*x i j) / tspOpt c := by
    simp only [sum_div]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hx.2.2.1 i j)
  have z := k.trans (mul_le_mul_of_nonneg_left cmp (by norm_num))
  rw [← mul_div_assoc] at z
  linarith [(le_div_iff₀ h).mp z]

end
