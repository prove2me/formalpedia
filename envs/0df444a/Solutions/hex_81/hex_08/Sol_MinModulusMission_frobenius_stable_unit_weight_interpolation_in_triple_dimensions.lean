-- Prove2me | solution 1 for MinModulusMission.frobenius_stable_unit_weight_interpolation_in_triple_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-22T22:10:49.360472+00:00
-- url     : https://prove2.me/submissions/afb362f8-a77b-42b0-a939-a9c3678da602

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! A uniform characteristic-two interpolation control. This is not a cyclic
tuple and supplies no lower bound for the min-modulus mission. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped CharTwo Classical

namespace CharTwoCubeInterpolation
variable {K : Type*} [Field K] [CharP K 2]

theorem root_facts (w : K) (hw : w^2+w+1=0) :
    w ≠ 0 ∧ w ≠ 1 ∧ w^2 ≠ 1 ∧ w ≠ w^2 ∧
      1+w=w^2 ∧ 1+w^2=w ∧ w^3=1 ∧ (w^2)^2=w := by
  have h0 : w ≠ 0 := by intro h; subst w; norm_num at hw
  have h1 : w ≠ 1 := by intro h; subst w; simp at hw
  have h2 : w^2=w+1 := by
    have he : w^2 = -(w+1) := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hw)
    simpa only [CharTwo.neg_eq] using he
  have h3 : w^3=1 := by
    calc
      _ = (w-1)*(w^2+w+1)+1 := by ring
      _ = 1 := by rw [hw]; ring
  have hb : 1+w^2=w := by rw [h2]; simp [add_comm, add_left_comm, add_assoc]
  have h21 : w^2 ≠ 1 := by intro h; rw [h] at hb; simp at hb; exact h0 hb.symm
  have h12 : w ≠ w^2 := by
    intro h
    have he : w=w+1 := h.trans h2
    simpa using he
  have h4 : (w^2)^2=w := by
    calc
      _ = w^3*w := by ring
      _ = w := by rw [h3, one_mul]
  exact ⟨h0,h1,h21,h12,by simpa [add_comm] using h2.symm,hb,h3,h4⟩

theorem positive_exponents {m : ℕ} (a : Fin m → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hs : ∑ i, a i ≤ m+1) :
    (∀ i, a i=1) ∨ ∃ i, a i=2 ∧ ∀ j, j ≠ i → a j=1 := by
  by_cases hall : ∀ i, a i=1
  · exact Or.inl hall
  · right
    obtain ⟨i,hi⟩ := not_forall.mp hall
    have hi2 : 2 ≤ a i := by have := ha i; omega
    let b : Fin m → ℕ := fun j => if j=i then 2 else 1
    have hb : ∀ j ∈ (univ : Finset (Fin m)), b j ≤ a j := by
      intro j _
      by_cases hj : j=i
      · simpa [b,hj] using hi2
      · simpa [b,hj] using ha j
    have hsum : ∑ j, b j = m+1 := by
      have he (j : Fin m) : b j = 1 + if j=i then 1 else 0 := by
        by_cases h : j=i <;> simp [b,h]
      simp_rw [he]
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, sum_ite_eq', mem_univ, if_true]
    have heq : (∑ j, b j) = ∑ j, a j := by
      have hle := sum_le_sum hb
      omega
    have he := (sum_eq_sum_iff_of_le hb).mp heq
    exact ⟨i,by simpa [b] using (he i (mem_univ i)).symm,
      fun j hj => by simpa [b,hj] using (he j (mem_univ j)).symm⟩

theorem root_power (w : K) (h3 : w^3=1) (q r : ℕ) : w^(3*q+r)=w^r := by
  rw [pow_add, pow_mul, h3, one_pow, one_mul]

theorem top_moment (w : K) (hw : w^2+w+1=0) (m : ℕ) :
    w^(m+1)*(1+w)^m+(w^2)^(m+1)*(1+w^2)^m=1 := by
  obtain ⟨_,_,_,_,ha,hb,h3,_⟩ := root_facts w hw
  rw [ha,hb,← pow_mul,← pow_mul,← pow_add,← pow_add]
  have hA : m+1+2*m=3*m+1 := by omega
  have hB : 2*(m+1)+m=3*m+2 := by omega
  rw [hA,hB,root_power w h3,root_power w h3]
  simp only [pow_one]
  rw [← ha]
  calc
    w+(1+w)=(w+w)+1 := by ring
    _=1 := by rw [CharTwo.add_self_eq_zero,zero_add]

theorem next_moment (w : K) (hw : w^2+w+1=0) (m : ℕ) (hm : 1 ≤ m) :
    w^(m+1)*((1+w^2)*(1+w)^(m-1))+
      (w^2)^(m+1)*((1+(w^2)^2)*(1+w^2)^(m-1))=0 := by
  obtain ⟨_,_,_,_,ha,hb,h3,h4⟩ := root_facts w hw
  rw [h4,ha,hb,← pow_mul,← pow_mul]
  have hA : m+1+1+2*(m-1)=3*m := by omega
  have hB : 2*(m+1)+2+(m-1)=3*(m+1) := by omega
  have hleft : w^(m+1)*(w*w^(2*(m-1)))=1 := by
    rw [← mul_assoc,← pow_succ,← pow_add]
    have h : m+1+1+2*(m-1)=3*m+0 := by omega
    rw [h,root_power w h3,pow_zero]
  have hright : w^(2*(m+1))*(w^2*w^(m-1))=1 := by
    rw [← mul_assoc,← pow_add,← pow_add,hB]
    simpa using root_power w h3 (m+1) 0
  rw [hleft,hright,CharTwo.add_self_eq_zero]

theorem product_one_exception {m : ℕ} (a : Fin m → ℕ) (i : Fin m)
    (hi : a i=2) (ha : ∀ j, j ≠ i → a j=1) (v : K) :
    (∏ j, (1+v^(a j)))=(1+v^2)*(1+v)^(m-1) := by
  rw [← mul_prod_erase _ _ (mem_univ i),hi]
  congr 1
  calc
    _ = ∏ _j ∈ (univ : Finset (Fin m)).erase i, (1+v) := by
      apply prod_congr rfl
      intro j hj
      rw [ha j (mem_erase.mp hj).1,pow_one]
    _ = _ := by simp

theorem weighted_moment (w : K) (hw : w^2+w+1=0) {m : ℕ}
    (a : Fin m → ℕ) (hs : ∑ i, a i ≤ m+1) :
    w^(m+1)*(∏ i, (1+w^(a i)))+
      (w^2)^(m+1)*(∏ i, (1+(w^2)^(a i))) =
      if ∀ i, a i=1 then 1 else 0 := by
  by_cases hz : ∃ i, a i=0
  · obtain ⟨i,hi⟩ := hz
    have hA : (∏ j, (1+w^(a j)))=0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    have hB : (∏ j, (1+(w^2)^(a j)))=0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    have hn : ¬ ∀ j, a j=1 := by intro h; have := h i; omega
    simp [hA,hB,hn]
  · have ha : ∀ i, 1 ≤ a i := by
      intro i
      have : a i ≠ 0 := fun hi => hz ⟨i,hi⟩
      omega
    rcases positive_exponents a ha hs with hall | ⟨i,hi,hrest⟩
    · rw [if_pos hall]
      simpa only [hall,pow_one,prod_const,card_univ,Fintype.card_fin] using top_moment w hw m
    · have hn : ¬ ∀ j, a j=1 := by intro h; have := h i; omega
      rw [if_neg hn,product_one_exception a i hi hrest,
        product_one_exception a i hi hrest]
      exact next_moment w hw m (by have := i.isLt; omega)

def cubePoint (w : K) {m : ℕ} (b : Fin m → Bool) : Fin m → K :=
  fun i => if b i then w else 1

theorem cube_sum (w : K) {m : ℕ} (a : Fin m → ℕ) :
    (∑ b : Fin m → Bool, ∏ i, (cubePoint w b i)^(a i)) =
      ∏ i, (1+w^(a i)) := by
  unfold cubePoint
  rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => (if b then w else 1)^(a i))]
  apply prod_congr rfl
  intro i _
  simp [add_comm]

theorem cube_interpolation_monomial (w : K) (hw : w^2+w+1=0) {m : ℕ}
    (a : Fin m → ℕ) (hs : ∑ i, a i ≤ m+1) :
    w^(m+1)*(∑ b : Fin m → Bool, ∏ i, (cubePoint w b i)^(a i))+
      (w^2)^(m+1)*(∑ b : Fin m → Bool, ∏ i, (cubePoint (w^2) b i)^(a i)) =
      if ∀ i, a i=1 then 1 else 0 := by
  rw [cube_sum,cube_sum]
  exact weighted_moment w hw a hs

noncomputable def bits (m : ℕ) : Finset (Fin m → Bool) :=
  univ.erase (fun _ => false)

theorem bits_card (m : ℕ) : (bits m).card=2^m-1 := by
  simp [bits,Fintype.card_fun]

abbrev Index (m : ℕ) := Bool × ↥(bits m)

theorem index_card (m : ℕ) : Fintype.card (Index m)=2^(m+1)-2 := by
  have hp : 1 ≤ 2^m := Nat.one_le_pow _ _ (by omega)
  simp only [Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,bits_card]
  rw [pow_succ]
  omega

theorem bits_has_true {m : ℕ} (b : ↥(bits m)) : ∃ i, b.val i=true := by
  have hn : b.val ≠ (fun _ => false) := (mem_erase.mp b.property).1
  by_contra h
  apply hn
  funext i
  cases hi : b.val i
  · rfl
  · exact False.elim (h ⟨i,hi⟩)

def point (w : K) {m : ℕ} (p : Index m) : Option (Fin m) → K
  | none => 1
  | some i => cubePoint (if p.1 then w else w^2) p.2.val i

theorem cubePoint_injective (w : K) (h1 : w ≠ 1) (m : ℕ) :
    Function.Injective (cubePoint w : (Fin m → Bool) → (Fin m → K)) := by
  intro b c he
  funext i
  have h := congrFun he i
  cases hb : b i <;> cases hc : c i <;> simp_all [cubePoint]

theorem point_injective (w : K) (hw : w^2+w+1=0) (m : ℕ) :
    Function.Injective (point w : Index m → Option (Fin m) → K) := by
  obtain ⟨_,h1,h21,h12,_,_,_,_⟩ := root_facts w hw
  intro p q he
  have ht : p.1=q.1 := by
    obtain ⟨i,hi⟩ := bits_has_true p.2
    have h := congrFun he (some i)
    cases hp : p.1 <;> cases hq : q.1 <;> cases hb : q.2.val i <;>
      simp_all [point,cubePoint,Ne.symm h12,Ne.symm h1,Ne.symm h21]
  apply Prod.ext ht
  apply Subtype.ext
  have hbase : (if p.1 then w else w^2) ≠ 1 := by
    cases p.1 <;> simp [h1,h21]
  apply cubePoint_injective _ hbase m
  funext i
  have h := congrFun he (some i)
  simpa only [point,ht] using h

theorem point_torus (w : K) (hw : w^2+w+1=0) {m : ℕ}
    (p : Index m) (i : Option (Fin m)) : point w p i ≠ 0 ∧ (point w p i)^3=1 := by
  obtain ⟨h0,_,_,_,_,_,h3,_⟩ := root_facts w hw
  have h6 : w^6=1 := by
    calc
      _=(w^3)^2 := by ring
      _=1 := by rw [h3,one_pow]
  cases i with
  | none => simp [point]
  | some i =>
    cases hp : p.1 <;> cases hb : p.2.val i <;>
      simp [point,cubePoint,hp,hb,h0,← pow_mul,h3,h6]

theorem point_frobenius (w : K) (hw : w^2+w+1=0) {m : ℕ}
    (p : Index m) (i : Option (Fin m)) :
    (point w p i)^2=point w (!p.1,p.2) i := by
  have h4 := (root_facts w hw).2.2.2.2.2.2.2
  cases i with
  | none => simp [point]
  | some i =>
    cases hp : p.1 <;> cases hb : p.2.val i <;> simp [point,cubePoint,hp,hb,h4]

theorem erased_cube_moment (w : K) (hw : w^2+w+1=0) {m : ℕ}
    (hdiv : 3 ∣ m+1) (a : Fin m → ℕ) (hs : ∑ i, a i ≤ m+1) :
    (∑ b ∈ bits m, ∏ i, (cubePoint w b i)^(a i))+
      (∑ b ∈ bits m, ∏ i, (cubePoint (w^2) b i)^(a i)) =
      if ∀ i, a i=1 then 1 else 0 := by
  obtain ⟨q,hq⟩ := hdiv
  have h3 := (root_facts w hw).2.2.2.2.2.2.1
  have hp : w^(m+1)=1 := by rw [hq,pow_mul,h3,one_pow]
  have hp2 : (w^2)^(m+1)=1 := by rw [← pow_mul,mul_comm, pow_mul,hp,one_pow]
  have h := cube_interpolation_monomial w hw a hs
  rw [hp,hp2,one_mul,one_mul] at h
  have hA := sum_erase_add (univ : Finset (Fin m → Bool))
    (fun b => ∏ i, (cubePoint w b i)^(a i)) (mem_univ (fun _ => false))
  have hB := sum_erase_add (univ : Finset (Fin m → Bool))
    (fun b => ∏ i, (cubePoint (w^2) b i)^(a i)) (mem_univ (fun _ => false))
  change (∑ b ∈ bits m, _)+_= _ at hA hB
  simp only [cubePoint, Bool.false_eq_true, if_false,one_pow,prod_const_one] at hA hB
  unfold cubePoint at h ⊢
  rw [← hA,← hB] at h
  have he (x y : K) : (x+1)+(y+1)=x+y := by
    calc
      _=(x+y)+(1+1) := by ring
      _=x+y := by rw [CharTwo.add_self_eq_zero,add_zero]
  rwa [he] at h

theorem indexed_moment (w : K) (hw : w^2+w+1=0) {m : ℕ}
    (hdiv : 3 ∣ m+1) (a : Fin m → ℕ) (hs : ∑ i, a i ≤ m+1) :
    (∑ p : Index m, ∏ i, (point w p (some i))^(a i)) =
      if ∀ i, a i=1 then 1 else 0 := by
  change (∑ p : Bool × ↥(bits m), ∏ i, (point w p (some i))^(a i)) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [point,Bool.false_eq_true,if_true,if_false]
  have hc (v : K) :
      (∑ b : ↥(bits m), ∏ i, (cubePoint v b.val i)^(a i)) =
        ∑ b ∈ bits m, ∏ i, (cubePoint v b i)^(a i) := by
    exact Finset.sum_coe_sort (bits m) (fun b => ∏ i, (cubePoint v b i)^(a i))
  rw [hc,hc]
  exact erased_cube_moment w hw hdiv a hs

theorem orbit_returns_after_three (w : K) (hw : w^2+w+1=0) {m : ℕ}
    (p0 p1 p3 : Index m) (u : Option (Fin m) → K)
    (h1 : ∀ i, point w p1 i=point w p0 i*u i)
    (h3 : ∀ i, point w p3 i=point w p0 i*(u i)^3) : p3=p0 := by
  have hu (i) : (u i)^3=1 := by
    have h := congrArg (fun x : K => x^3) (h1 i)
    rw [mul_pow,(point_torus w hw p1 i).2,(point_torus w hw p0 i).2,one_mul] at h
    exact h.symm
  apply point_injective w hw m
  funext i
  rw [h3 i,hu i,mul_one]

noncomputable def topExponent (m : ℕ) : Option (Fin m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

theorem homogeneous_interpolation (w : K) (hw : w^2+w+1=0) {m : ℕ}
    (hdiv : 3 ∣ m+1) (f : MvPolynomial (Option (Fin m)) K)
    (hf : f.IsHomogeneous (m+1)) :
    (∑ p : Index m, MvPolynomial.eval (point w p) f)=f.coeff (topExponent m) := by
  have hmon (d : Option (Fin m) →₀ ℕ) (hd : d ∈ f.support) :
      (∑ p : Index m, ∏ j, (point w p j)^(d j)) =
        if d=topExponent m then 1 else 0 := by
    have hdeg : d none + ∑ i, d (some i)=m+1 := by
      have h := hf.degree_eq_sum_deg_support hd
      have hs : (∑ j ∈ d.support, d j)=∑ j, d j :=
        sum_subset (subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
      rw [hs,Fintype.sum_option] at h
      exact h.symm
    have he : d=topExponent m ↔ ∀ i, d (some i)=1 := by
      constructor
      · intro h
        subst d
        simp [topExponent]
      · intro h
        have h0 : d none=1 := by
          simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hdeg
          omega
        ext j
        cases j <;> simp [topExponent,h,h0]
    simp only [Fintype.prod_option,point,one_pow,one_mul,he]
    exact indexed_moment w hw hdiv (fun i => d (some i)) (by omega)
  simp_rw [MvPolynomial.eval_eq']
  rw [sum_comm]
  calc
    _ = ∑ d ∈ f.support, f.coeff d * (if d=topExponent m then 1 else 0) := by
      apply sum_congr rfl
      intro d hd
      rw [← mul_sum,hmon d hd]
    _ = f.coeff (topExponent m) := by
      simp only [mul_ite,mul_one,mul_zero]
      by_cases h : topExponent m ∈ f.support
      · simp [h]
      · simp [h,MvPolynomial.notMem_support_iff.mp h]

theorem finite_model (w : K) (hw : w^2+w+1=0) (m : ℕ) (hdiv : 3 ∣ m+1) :
    ∃ S : Finset (Option (Fin m) → K),
      S.card=2^(m+1)-2 ∧
      (∀ p ∈ S, p none=1 ∧ ∀ i, p i ≠ 0 ∧ (p i)^3=1) ∧
      (∀ p ∈ S, (fun i => (p i)^2) ∈ S) ∧
      (∀ f : MvPolynomial (Option (Fin m)) K, f.IsHomogeneous (m+1) →
        (∑ p ∈ S, MvPolynomial.eval p f)=f.coeff (topExponent m)) := by
  let S := (univ : Finset (Index m)).image (point w)
  refine ⟨S,?_,?_,?_,?_⟩
  · simpa only [S,card_image_of_injective _ (point_injective w hw m),card_univ]
      using index_card m
  · intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact ⟨rfl,point_torus w hw q⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨(!q.1,q.2),mem_univ _,?_⟩
    funext i
    exact (point_frobenius w hw q i).symm
  · intro f hf
    rw [show S=univ.image (point w) from rfl,
      sum_image (fun p _ q _ h => point_injective w hw m h)]
    exact homogeneous_interpolation w hw hdiv f hf

theorem root_exists : ∃ w : GaloisField 2 2, w^2+w+1=0 := by
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 2)=4 := by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card 2 (n := 2) (by decide)
  have hex : ∃ w : GaloisField 2 2, w ≠ 0 ∧ w ≠ 1 := by
    by_contra! h
    have hs : (univ : Finset (GaloisField 2 2)) ⊆ {0,1} := by
      intro x _
      by_cases hx : x=0
      · simp [hx]
      · simp [h x hx]
    have hb := card_le_card hs
    simp [hc] at hb
  obtain ⟨w,h0,h1⟩ := hex
  refine ⟨w,?_⟩
  have hp : w^4=w := by simpa [hc] using FiniteField.pow_card w
  have hm : w*(w-1)*(w^2+w+1)=0 := by
    calc
      _=w^4-w := by ring
      _=0 := by rw [hp]; ring
  exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1))

theorem exists_unit_weight_model (m : ℕ) (hdiv : 3 ∣ m+1) :
    ∃ S : Finset (Option (Fin m) → GaloisField 2 2),
      S.card=2^(m+1)-2 ∧
      (∀ p ∈ S, p none=1 ∧ ∀ i, p i ≠ 0 ∧ (p i)^3=1) ∧
      (∀ p ∈ S, (fun i => (p i)^2) ∈ S) ∧
      (∀ f : MvPolynomial (Option (Fin m)) (GaloisField 2 2),
        f.IsHomogeneous (m+1) →
        (∑ p ∈ S, MvPolynomial.eval p f)=
          f.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1))) := by
  obtain ⟨w,hw⟩ := root_exists
  exact finite_model w hw m hdiv

end CharTwoCubeInterpolation

theorem solution (m : ℕ) (hdiv : 3 ∣ m+1) :
    ∃ S : Finset (Option (Fin m) → GaloisField 2 2),
      S.card=2^(m+1)-2 ∧
      (∀ p ∈ S, p none=1 ∧ ∀ i, p i ≠ 0 ∧ (p i)^3=1) ∧
      (∀ p ∈ S, (fun i => (p i)^2) ∈ S) ∧
      (∀ f : MvPolynomial (Option (Fin m)) (GaloisField 2 2),
        f.IsHomogeneous (m+1) →
        (∑ p ∈ S, MvPolynomial.eval p f)=
          f.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1))) := by
  exact CharTwoCubeInterpolation.exists_unit_weight_model m hdiv

#print axioms solution
