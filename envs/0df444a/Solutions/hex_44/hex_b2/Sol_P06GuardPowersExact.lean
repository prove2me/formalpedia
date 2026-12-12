-- Prove2me | solution 1 for P06GuardPowersExact
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:39:02.941184+00:00
-- url     : https://prove2.me/submissions/b1288088-87cb-47f4-a34e-cbd97d22bd16

import Definitions.hex_ba.hex_4e.Def_P06GuardPowers
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod

noncomputable section
namespace GuardPower
open MvPolynomial
variable {r : Nat}

def S (r : Nat) : Poly r := ∑ i, X i

theorem term_add (e f : Vector r) : term (e+f) = term e * term f := by
  simp [term,monomial_mul]

theorem term_zero : term (0 : Vector r) = 1 := rfl

theorem weight_add (e f : Vector r) : weight (e+f) = weight e + weight f := by
  simp [weight,Finset.sum_add_distrib]

theorem weight_single (i : Fin r) (n : Nat) : weight (Finsupp.single i n) = n := by
  simp [weight,Finsupp.single_apply]

theorem exact_weight (m : Nat) (e : Vector r) (h : Allocate m e) : weight e = m := by
  induction m using Nat.strong_induction_on generalizing e with
  | h m ih =>
    rw [Allocate] at h
    split at h
    · subst e; simp [weight]; omega
    · split at h
      · obtain ⟨f,hf,rfl⟩ := h
        rw [weight_add,ih (m/2) (by omega) _ hf]; omega
      · obtain ⟨f,hf,i,rfl⟩ := h
        rw [weight_add,weight_add,weight_single,ih (m/2) (by omega) _ hf]; omega

theorem double_inj {e f : Vector r} (h : e+e = f+f) : e = f := by
  ext i
  have he := congrArg (fun t : Vector r => t i) h
  simp only [Finsupp.add_apply] at he; omega

def put (u : Vector r × Fin r) := u.1 + u.1 + Finsupp.single u.2 1

theorem put_inj : Function.Injective (put (r:=r)) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  change e+e+Finsupp.single i 1 = f+f+Finsupp.single j 1 at h
  have hj : i = j := by
    by_cases ok : i = j
    · exact ok
    have he := congrArg (fun t : Vector r => t i) h
    simp [ok] at he
    omega
  subst j
  have hh := double_inj (add_right_cancel h)
  rw [hh]

theorem square_sum (T : Finset (Vector r)) :
    (∑ e ∈ T, term e)^2 = ∑ e ∈ T, term (e+e) := by
  have h2 : (2 : Poly r) = 0 := by
    have h := congrArg (C (σ := Fin r)) (show (1 : ZMod 2) + 1 = 0 by decide)
    rw [map_add,map_one,map_zero,one_add_one_eq_two] at h
    exact h
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_sq,ih,h2,zero_mul,zero_mul,
        add_zero,pow_two,term_add]

theorem expansion (r m : Nat) : ∃ T : Finset (Vector r),
    (∀ e, e ∈ T ↔ Allocate m e) ∧ S r ^ m = ∑ e ∈ T, term e := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · subst m; exact ⟨{0},by intro e; rw [Allocate]; simp,by simp [term_zero]⟩
    obtain ⟨T,hT,hE⟩ := ih (m/2) (by omega)
    have sq : S r ^ (m/2*2) = ∑ e ∈ T, term (e+e) := by rw [pow_mul,hE,square_sum]
    by_cases he : m%2 = 0
    · refine ⟨T.image (fun e => e+e),?_,?_⟩
      · intro e; rw [Allocate]; simp [hz,he,hT,eq_comm]
      · rw [Finset.sum_image (by intro u _ v _ hh; exact double_inj hh)]
        exact (congrArg (fun j => S r ^ j) (show m=m/2*2 by omega)).trans sq
    · refine ⟨(T ×ˢ Finset.univ).image put,?_,?_⟩
      · intro e
        rw [Allocate]
        simp only [hz,he,↓reduceDIte,↓reduceIte,Finset.mem_image,Finset.mem_product,
          Finset.mem_univ,and_true,Prod.exists,hT,put]
        constructor
        · rintro ⟨f,i,hf,hh⟩; exact ⟨f,hf,i,hh.symm⟩
        · rintro ⟨f,hf,i,hh⟩; exact ⟨f,i,hf,hh.symm⟩
      · rw [Finset.sum_image (fun _ _ _ _ he => put_inj he),Finset.sum_product]
        calc
          _ = S r ^ (m/2*2+1) := congrArg (fun j => S r ^ j) (by omega)
          _ = _ := by
            rw [pow_succ,sq,Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro e _
            rw [S,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            exact (term_add (e+e) (Finsupp.single i 1)).symm

end GuardPower
end

noncomputable section
namespace GuardPower
open MvPolynomial
variable {r m : Nat} {a : Fin r → Nat}

theorem single_term (i : Fin r) (k : Nat) :
    term (Finsupp.single i k) = (X i : Poly r)^k := by
  induction k with
  | zero => simp [term_zero]
  | succ k ih =>
    rw [Finsupp.single_add,term_add,ih,pow_succ]; rfl

theorem scale_term {R : Type} [Field R] (j : Poly r →+* R) (c : R) (e : Vector r) :
    eval₂Hom (j.comp C) (fun i => j (X i) / c) (term e) = j (term e) / c^weight e := by
  induction e using Finsupp.induction with
  | zero => simp [term_zero,weight]
  | @single_add i k f _ _ ih =>
    rw [term_add,map_mul,ih,weight_add,weight_single,single_term,map_pow,eval₂Hom_X',
        div_pow,div_mul_div_comm,map_mul,map_pow,pow_add]

theorem nonzero_sum (h : 2 ≤ r) : S r ≠ 0 := by
  let i : Fin r := ⟨0,by omega⟩
  intro he
  have hx := congrArg (eval (fun j : Fin r => if j=i then (1 : ZMod 2) else 0)) he
  simp [S] at hx

theorem homogenize {K : Type} [Field K] (j : Poly r →+* K) (hi : Function.Injective j)
    (h : 2 ≤ r) (hc : Certificate a m) : ∃ L : Finset (Vector r),
    (∀ e ∈ L, ∃ i, a i ≤ e i) ∧ S r ^ m = ∑ e ∈ L, term e * S r ^ (m-weight e) := by
  obtain ⟨L,hl,hc⟩ := hc
  refine ⟨L,fun e he => (hl e he).2,?_⟩
  let c := j (S r)
  have hn : c ≠ 0 := by
    change j (S r) ≠ 0
    rw [← map_zero j]; exact hi.ne (nonzero_sum h)
  have hv : (∑ i, j (X i) / c) = 1 := by
    simp only [div_eq_mul_inv,← Finset.sum_mul,← map_sum]
    exact mul_inv_cancel₀ hn
  have he := hc K (j.comp C) (fun i => j (X i) / c) hv
  apply hi
  rw [map_sum,map_pow]
  change c^m = _
  calc
    _ = (∑ e ∈ L, eval₂Hom (j.comp C) (fun i => j (X i) / c) (term e)) * c^m := by rw [he,one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      rw [scale_term j c e,map_mul,map_pow]
      change j (term e) / c^weight e * c^m = j (term e) * c^(m-weight e)
      calc
        _ = (j (term e) / c^weight e * c^weight e) * c^(m-weight e) := by
          rw [mul_assoc,← pow_add,Nat.add_sub_of_le (hl e he).1]
        _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]

theorem coeff_power (e : Vector r) (he : Allocate m e) : coeff e (S r ^ m) = 1 := by
  classical
  obtain ⟨T,hT,hp⟩ := expansion r m
  rw [hp,coeff_sum,Finset.sum_eq_single_of_mem e ((hT e).mpr he)]
  · simp [term]
  · intro f _ hf; simp [term,hf]

theorem obstruction (h : 2 ≤ r) (hc : Certificate a m) : ¬Bad a m := by
  classical
  rintro ⟨e,he,hsmall⟩
  let K := FractionRing (Poly r)
  let _ : Field K := IsFractionRing.toField (Poly r)
  obtain ⟨L,hl,hh⟩ := homogenize (algebraMap (Poly r) K) (IsFractionRing.injective (Poly r) K) h hc
  have heq := coeff_power e he
  rw [hh,coeff_sum,Finset.sum_eq_zero] at heq
  · exact zero_ne_one heq
  · intro f hf
    obtain ⟨i,hi⟩ := hl f hf
    obtain ⟨T,_,ht⟩ := expansion r (m-weight f)
    rw [ht,Finset.mul_sum,coeff_sum]
    apply Finset.sum_eq_zero
    intro g _
    have hne : f+g ≠ e := by
      intro eq
      have hu := hsmall i
      rw [← eq,Finsupp.add_apply] at hu; omega
    rw [← term_add,term,coeff_monomial,if_neg hne]

theorem sufficient (h : ¬Bad a m) : Certificate a m := by
  classical
  obtain ⟨T,hT,hp⟩ := expansion r m
  refine ⟨T,?_,?_⟩
  · intro e he
    have ha := (hT e).mp he
    refine ⟨(exact_weight m e ha).le,?_⟩
    apply Classical.byContradiction
    intro hn
    exact h ⟨e,ha,fun i => Nat.lt_of_not_le (fun hi => hn ⟨i,hi⟩)⟩
  · intro R _ f v hv
    rw [← map_sum,← hp,map_pow,S,map_sum]
    simp only [eval₂Hom_X',hv,one_pow]

theorem upward {j : Nat} (hm : m ≤ j) (hc : Certificate a m) : Certificate a j := by
  obtain ⟨T,ht,he⟩ := hc
  exact ⟨T,fun e h => ⟨(ht e h).1.trans hm,(ht e h).2⟩,he⟩

theorem optimum (hr : 2 ≤ r) (ha : ∀ i, 0 < a i) : ∃ M : Nat, Bad a M ∧
    (∀ j, Bad a j → j ≤ M) ∧ ∀ m, Certificate a m ↔ M+1 ≤ m := by
  classical
  have hex : ∃ j, Certificate a j := by
    refine ⟨(∑ i, a i)+1,sufficient ?_⟩
    rintro ⟨e,he,hsmall⟩
    have hb : weight e ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => (hsmall i).le
    rw [exact_weight _ _ he] at hb; omega
  have hmin := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by
    intro hz
    rw [hz] at hmin
    exact obstruction hr hmin ⟨0,by rw [Allocate]; simp,by simpa using ha⟩
  refine ⟨Nat.find hex-1,?_,?_,?_⟩
  · by_contra hb
    have := Nat.find_min' hex (sufficient hb); omega
  · intro j hj
    have hh : ¬ Nat.find hex ≤ j := fun h => obstruction hr (upward h hmin) hj
    omega
  · intro j
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)]
    exact ⟨fun hc => Nat.find_min' hex hc,fun hj => upward hj hmin⟩
end GuardPower
end

theorem solution : ∀ (r : Nat) (a : Fin r → Nat), 2 ≤ r → (∀ i, 0 < a i) →
    ∃ M : Nat, GuardPower.Bad a M ∧ (∀ j, GuardPower.Bad a j → j ≤ M) ∧
      ∀ m, GuardPower.Certificate a m ↔ M+1 ≤ m := by
  intro r a hr ha
  exact GuardPower.optimum hr ha
