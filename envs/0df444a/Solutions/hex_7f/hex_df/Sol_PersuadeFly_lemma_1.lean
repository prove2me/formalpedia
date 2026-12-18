-- Prove2me | solution 1 for PersuadeFly.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T22:30:17.021924+00:00
-- url     : https://prove2.me/submissions/5f578adb-3d37-468c-928e-6c24e625579a

import Mathlib
import Definitions.hex_29.hex_63.Def_PersuadeFly_iidEventProb
import Definitions.hex_92.hex_83.Def_PersuadeFly_empiricalDist
import Definitions.hex_69.hex_1b.Def_PersuadeFly_l1Dist
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
namespace EntropyProof
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1)
def w {n : ℕ} (x : Fin n → A) : ℝ := ∏ i, p (x i)
def avg {n : ℕ} (f : (Fin n → A) → ℝ) : ℝ := ∑ x, w p x * f x
def changes {n : ℕ} (f : (Fin n → A) → ℝ) (c : ℝ) : Prop :=
  ∀ i : Fin n, ∀ x y, (∀ j, j ≠ i → x j = y j) → f x - f y ≤ c
include hp hm in
lemma oneCoordinate (f : A → ℝ) (c t : ℝ) (hf : ∀ a b, f a - f b ≤ c) :
    ∑ a, p a * exp (t * (f a - ∑ b, p b * f b)) ≤ exp (c^2*t^2/8) := by
  obtain ⟨a,_,lo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let q := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hm,ENNReal.ofReal_one])
  have r (b) : (q b).toReal = p b := ENNReal.toReal_ofReal (hp b)
  have m : AEMeasurable f q.toMeasure := (measurable_of_finite f).aemeasurable
  have h := (hasSubgaussianMGF_of_mem_Icc m (a:=f a) (b:=f a+c)
    (ae_of_all _ fun i => ⟨lo _ (Finset.mem_univ _),by linarith [hf i a]⟩)).mgf_le t
  unfold mgf at h
  rw [PMF.integral_eq_sum,PMF.integral_eq_sum] at h
  simp only [r,smul_eq_mul,add_sub_cancel_left] at h
  refine h.trans_eq (congrArg exp ?_)
  push_cast
  rw [Real.norm_eq_abs]
  ring_nf
  <;> simp [sq_abs, mul_comm]

lemma splitSum {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    avg p f = ∑ x : Fin n → A, w p x * ∑ a, p a * f (Fin.cons a x) := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp (fun x => w p x * f x),
    Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change w p (Fin.cons a x) * f (Fin.cons a x) = _
  simp only [w,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

include hp hm in
lemma boundedMGF {n : ℕ} (f : (Fin n → A) → ℝ) (c t : ℝ) (hf : changes f c) :
    avg p (fun x => exp (t * (f x - avg p f))) ≤ exp (n * (c^2*t^2/8)) := by
  induction n with
  | zero => simp [avg,w]
  | succ n ih =>
    let g (x : Fin n → A) := ∑ a, p a * f (Fin.cons a x)
    have hg : changes g c := by
      intro i x y he
      unfold g
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ a, p a * c := by
          apply Finset.sum_le_sum
          intro a _
          rw [← mul_sub]
          apply mul_le_mul_of_nonneg_left _ (hp a)
          apply hf i.succ
          intro j hj
          cases j using Fin.cases with
          | zero => simp
          | succ j => simpa using he j (by intro h; apply hj; rw [h])
        _ = c := by rw [← Finset.sum_mul,hm,one_mul]
    have eq : avg p f = avg p g := splitSum p f
    let b := c^2*t^2/8
    rw [splitSum,eq,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih g hg) (exp_pos b).le)
    unfold avg
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hp _)
    have hx : ∀ a b, f (Fin.cons a x) - f (Fin.cons b x) ≤ c := by
      intro a b
      apply hf 0
      intro j hj
      cases j using Fin.cases with
      | zero => contradiction
      | succ j => simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (oneCoordinate p hp hm _ c t hx) (exp_pos _).le)
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    change p a * exp (t * (f (Fin.cons a x) - avg p g)) =
      exp (t * (g x - avg p g)) * (p a * exp (t * (f (Fin.cons a x) - g x)))
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
open PersuadeFly
variable [DecidableEq A]
def cnt {n : ℕ} (x : Fin n → A) (a : A) : ℝ :=
  ∑ i, if x i = a then 1 else 0
lemma cntF {n : ℕ} (x : Fin n → A) (a : A) :
    empiricalDist n x a = cnt x a / n := by
  simp only [empiricalDist,cnt,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
lemma cntS {n : ℕ} (x : Fin n → A) : ∑ a, cnt x a = n := by
  unfold cnt
  rw [Finset.sum_comm]
  simp
include hm in
lemma total (n : ℕ) : ∑ x : Fin n → A, w p x = 1 := by
  unfold w
  rw [← Fintype.prod_sum (fun _ : Fin n => p)]
  simp [hm]
include hm in
lemma variance (a : A) (n : ℕ) :
    (∑ x : Fin n → A, w p x * (cnt x a - n*p a)^2) = n * (p a - (p a)^2) := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have step (x : Fin n → A) :
        ∑ b, p b * (cnt (Fin.cons b x) a - ((n+1:ℕ):ℝ)*p a)^2 =
          (cnt x a - n*p a)^2 + (p a - (p a)^2) := by
      let u := cnt x a - n*p a
      have e (b : A) : p b * (cnt (Fin.cons b x) a - ((n+1:ℕ):ℝ)*p a)^2 =
          p b * (u-p a)^2 + if b = a then p a * (2*(u-p a)+1) else 0 := by
        have r : cnt (Fin.cons b x) a = (if b=a then 1 else 0) + cnt x a := by
          unfold cnt; rw [Fin.sum_univ_succ]; simp
        rw [r,Nat.cast_succ]
        unfold u
        by_cases h : b = a
        · subst b; rw [if_pos rfl,if_pos rfl];ring
        · rw [if_neg h,if_neg h];ring
      simp_rw [e]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hm]
      simp [u]
      ring
    change avg p (fun x : Fin (n+1) → A => (cnt x a - ((n+1:ℕ):ℝ)*p a)^2) = _
    rw [splitSum]
    simp_rw [step,mul_add (w p _)]
    rw [Finset.sum_add_distrib,ih,← Finset.sum_mul,total p hm,Nat.cast_succ]
    ring

include hp hm in
lemma mean (n : ℕ) (hn : 0 < n) :
    avg p (fun x : Fin n → A => l1Dist (empiricalDist n x) p) ≤ √((Fintype.card A:ℝ)/n) := by
  let r := √((Fintype.card A:ℝ)/n)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = (Fintype.card A:ℝ)/n := Real.sq_sqrt (by positivity)
  have h (a : A) :
      2*r*(∑ x : Fin n → A, w p x * |empiricalDist n x a - p a|) ≤
        1/(n:ℝ) + r^2*p a := by
    calc
      _ ≤ ∑ x : Fin n → A, w p x * ((1 + r^2*(cnt x a - n*p a)^2)/n) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        rw [mul_left_comm, cntF,div_sub' (by positivity),abs_div,abs_of_pos (show (0:ℝ) < n by positivity)]
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hp _)
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [sq_nonneg (1-r*|cnt x a - n*p a|),
          congrArg (fun z => r^2*z) (sq_abs (cnt x a - n*p a))]
      _ ≤ _ := by
        simp only [← mul_div_assoc,mul_add,mul_one,mul_left_comm (w p _) (r^2)]
        rw [← Finset.sum_div,Finset.sum_add_distrib,total p hm,← Finset.mul_sum,variance p hm]
        field_simp
        nlinarith only [mul_nonneg (show (0:ℝ) ≤ n by positivity) (sq_nonneg (r*p a))]
  have H := Finset.sum_le_sum (s:=Finset.univ) fun a _ => h a
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.sum_add_distrib,← Finset.mul_sum,hm,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  simp only [← Finset.mul_sum,mul_one,← mul_div_assoc] at H
  change avg p _ ≤ r
  unfold avg l1Dist
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  exact H.trans_eq (by rw [← hr2];ring)
lemma sensitivity {n : ℕ} (hn : 0 < n) :
    changes (fun x : Fin n → A => l1Dist (empiricalDist n x) p) (2 / n) := by
  intro i x y h
  unfold l1Dist
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, ((if x i = a then (1:ℝ) else 0) + (if y i = a then 1 else 0)) / n := by
      apply Finset.sum_le_sum
      intro a _
      have d : cnt x a - cnt y a =
          (if x i = a then 1 else 0) - (if y i = a then 1 else 0) := by
        unfold cnt
        rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        intro j _ hj
        rw [h j hj,sub_self]
      refine (abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [sub_sub_sub_cancel_right,cntF,cntF,← sub_div,d,abs_div,abs_of_pos (show (0:ℝ)<n by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      split_ifs <;> norm_num
    _ = _ := by rw [← Finset.sum_div,Finset.sum_add_distrib]; simp; ring

include hm hp in
lemma cap {n : ℕ} (hn : 0 < n) (x : Fin n → A) :
    l1Dist (empiricalDist n x) p ≤ 2 := by
  calc
    _ ≤ ∑ a, (empiricalDist n x a + p a) := by
      apply Finset.sum_le_sum
      intro a _
      have u : 0 ≤ empiricalDist n x a := by unfold empiricalDist;positivity
      exact abs_le.mpr ⟨by linarith [hp a],by linarith [hp a]⟩
    _ = _ := by
      rw [Finset.sum_add_distrib,hm]
      simp_rw [cntF]
      rw [← Finset.sum_div,cntS,div_self (by positivity)]
      norm_num

include hp hm in
lemma concentration (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : 0 < u) :
    iidEventProb p n {x | √((Fintype.card A:ℝ)/n)*(1+u) ≤ l1Dist (empiricalDist n x) p} ≤
      exp (-((Fintype.card A:ℝ)*u^2/2)) := by
  let f := fun x : Fin n → A => l1Dist (empiricalDist n x) p
  let r := √((Fintype.card A:ℝ)/n)
  let t := n*r*u
  have ht : 0 < t := by unfold t r; positivity
  have r2 : r^2 = (Fintype.card A:ℝ)/n := Real.sq_sqrt (by positivity)
  have eq : n*((2/(n:ℝ))^2*t^2/8) = -((Fintype.card A:ℝ)*u^2/2) + t*(r*u) := by
    unfold t
    have a : (Fintype.card A:ℝ) = r^2*n := by rw [r2];field_simp
    rw [a]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (exp_pos (t*(r*u)))
  rw [← exp_add,← eq]
  refine le_trans ?_ (boundedMGF p hp hm f _ t (sensitivity p hn))
  unfold iidEventProb avg
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hx : 0 ≤ w p x := Finset.prod_nonneg fun i _ => hp _
  by_cases e : r*(1+u) ≤ f x
  · rw [Set.indicator_of_mem (show x ∈ {x | r*(1+u) ≤ f x} from e)]
    apply mul_le_mul_of_nonneg_left _ hx
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ht.le
    change r*u ≤ f x - avg p f
    linarith [show avg p f ≤ r from mean p hp hm n hn]
  · rw [Set.indicator_of_notMem (show x ∉ {x | r*(1+u) ≤ f x} from e),zero_mul]
    exact mul_nonneg hx (exp_pos _).le

end EntropyProof
open PersuadeFly EntropyProof

theorem solution {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω]
    (μ : Ω → ℝ) (hμ : μ ∈ stdSimplex ℝ Ω) (t : ℕ) (Φt : ℝ) (hΦ0 : 0 < Φt)
    (hΦ1 : Φt ≤ 2 * Real.sqrt t) :
    iidEventProb μ t {s | Real.sqrt ((Fintype.card Ω : ℝ) / t) * (1 + Φt) ≤ l1Dist (empiricalDist t s) μ} ≤
      Real.exp (-(3 * Φt ^ 2 * Real.sqrt (Fintype.card Ω) / 56)) *
        (if Real.sqrt ((Fintype.card Ω : ℝ) / t) * (1 + Φt) ≤ 2 then 1 else 0) := by
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  have ht : 0 < t := by
    by_contra! h
    have e : t = 0 := by omega
    rw [e,Nat.cast_zero,Real.sqrt_zero,mul_zero] at hΦ1
    exact hΦ0.not_ge hΦ1
  have hp : ∀ a, 0 ≤ μ a := hμ.1
  have hm : ∑ a, μ a = 1 := hμ.2
  split
  · rw [mul_one]
    refine (concentration μ hp hm t ht Φt hΦ0).trans (Real.exp_le_exp.mpr ?_)
    have h : (1:ℝ) ≤ Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α:=Ω)
    have h1 : √(Fintype.card Ω:ℝ) ≤ Fintype.card Ω := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith⟩
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg Φt),
      mul_nonneg (sq_nonneg Φt) (Nat.cast_nonneg (Fintype.card Ω) : (0:ℝ) ≤ _)]
  · rename_i h
    rw [mul_zero]
    unfold iidEventProb
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x _
    apply Set.indicator_of_notMem
    exact fun e => h (le_trans e (cap μ hp hm ht x))

end
