-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.scalar_budget_of_real_three
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T12:42:05.094654+00:00
-- url     : https://prove2.me/submissions/a45ac691-696e-45c1-925f-ecead2464eb6

import Theorems.hex_9f.hex_ac.Thm_HlawkaSchatten_DiagonalConstruction_real_bound_of_fin_three
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaBudgetReverse
open Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A finite test for a single choice of the three nonnegative prices.
Any obstruction would be a finite randomization that loses on every coordinate. -/
private theorem prices {X : Type} (pay : X → Fin 3 → ℝ) (zero : ∃ x, pay x = 0)
    (test : ∀ (ι : Type) [Fintype ι] (t : ι → ℝ) (x : ι → X), (∀ i, 0 ≤ t i) →
      ∃ j, 0 ≤ ∑ i, t i * pay (x i) j) :
    ∃ a : Fin 3 → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = 1 ∧ ∀ x, 0 ≤ ∑ j, a j * pay x j := by
  let N : Set (Fin 3 → ℝ) := {v | ∀ j, v j < 0}
  have cv : Convex ℝ N := by
    intro x hx y hy a b ha hb hsum j
    change a * x j + b * y j < 0
    rcases ha.eq_or_lt with h|h
    · subst a
      rw [zero_add] at hsum
      simpa [hsum] using hy j
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (hx j))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy j).le)
  have op : IsOpen N := by
    change IsOpen {v : Fin 3 → ℝ | ∀ j, v j < 0}
    simp_rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const
  have sep : Disjoint N (convexHull ℝ (range pay)) := by
    apply Set.disjoint_left.mpr
    intro v hn hc
    obtain ⟨ι,F,t,z,ht,_,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hc
    choose x hx using hz
    obtain ⟨j,hj⟩ := test ι t x ht
    exact (hn j).not_ge (by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hx] using hj)
  obtain ⟨f,u,hN,hC⟩ := geometric_hahn_banach_open cv op (convex_convexHull ℝ _) sep
  have up : u ≤ 0 := by simpa using hC 0 (subset_convexHull ℝ _ zero)
  let e : Fin 3 → ℝ := fun _ => 1
  have neg : -e ∈ N := fun j => by change -(1:ℝ) < 0; norm_num
  have pos : 0 < f e := by
    have h := (hN _ neg).trans_le up
    rwa [map_neg,neg_lt_zero] at h
  have low : 0 ≤ u := by
    by_contra! fail
    have h := hN ((u / f e) • e) (fun j => by
      change u / f e * 1 < 0
      rw [mul_one]
      exact div_neg_of_neg_of_pos fail pos)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ pos.ne'] at h
    exact lt_irrefl _ h
  let b (j : Fin 3) : Fin 3 → ℝ := Pi.single j 1
  have nn (j : Fin 3) : 0 ≤ f (b j) := by
    by_contra! fail
    have h := hN ((f e / f (b j)) • b j - e) (fun i => by
      change f e / f (b j) * b j i - 1 < 0
      have hb : 0 ≤ b j i := by simp [b, Pi.single_apply]; split <;> norm_num
      exact sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg (div_neg_of_pos_of_neg pos fail).le hb).trans_lt zero_lt_one))
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ fail.ne,sub_self] at h
    exact up.not_gt h
  let a (j : Fin 3) := f (b j) / f e
  have eval (v : Fin 3 → ℝ) : (∑ j, a j * v j) = f v / f e := by
    have hv : (∑ j, v j • b j) = v := by
      ext i
      simp [Finset.sum_apply,b,Pi.single_apply]
    conv => rhs; arg 1; rw [← hv]
    rw [map_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul]
    unfold a
    ring
  refine ⟨a,fun j => div_nonneg (nn j) pos.le,?_,?_⟩
  · simpa [e,div_self pos.ne'] using (eval e).trans (div_self pos.ne')
  · intro x
    rw [eval]
    exact div_nonneg (low.trans (hC _ (subset_convexHull ℝ _ (mem_range_self x)))) pos.le


private noncomputable def moment (q y : ℝ) := |y|^q

private def signCenters (a b c : ℝ) : Fin 4 → ℝ := ![a+b+c,a-b-c,-a+b-c,-a-b+c]

private noncomputable def dualGradient (q x : ℝ) : ℝ :=
  (max x 0)^(q-1)-(max (-x) 0)^(q-1)

private theorem dualGradient_of_nonneg {q x : ℝ} (hq : 1 < q) (hx : 0 ≤ x) :
    dualGradient q x = x^(q-1) := by
  simp [dualGradient,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem dualGradient_of_nonpos {q x : ℝ} (hq : 1 < q) (hx : x ≤ 0) :
    dualGradient q x = -(-x)^(q-1) := by
  simp [dualGradient,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem continuous_dualGradient {q : ℝ} (hq : 1 < q) :
    Continuous (dualGradient q) := by
  unfold dualGradient
  exact ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (sub_pos.mpr hq).le)).sub
    ((continuous_id.neg.max continuous_const).rpow_const
      (fun _ => Or.inr (sub_pos.mpr hq).le))

private theorem dualGradient_mul {q x : ℝ} (hq : 1 < q) :
    dualGradient q x*x = moment q x := by
  have he : q-1+1 ≠ 0 := by linarith only [hq]
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx, moment,abs_of_nonneg hx,
      ← Real.rpow_add_one' hx he,sub_add_cancel]
  · rw [dualGradient_of_nonpos hq hx.le, moment,abs_of_neg hx]
    calc
      _ = (-x)^(q-1)*(-x) := by ring
      _ = _ := by rw [← Real.rpow_add_one' (neg_nonneg.mpr hx.le) he,sub_add_cancel]

private theorem abs_dualGradient {q x : ℝ} (hq : 1 < q) :
    |dualGradient q x| = |x|^(q-1) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx,abs_of_nonneg hx,
      abs_of_nonneg (Real.rpow_nonneg hx _)]
  · rw [dualGradient_of_nonpos hq hx.le,abs_neg,abs_of_neg hx,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx.le) _)]

private theorem balancing_center {q : ℝ} (hq : 1 < q) (w c : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ h : ℝ, ∑ i, w i*dualGradient q ((c i-h)/2) = 0 := by
  let l := min (min (c 0) (c 1)) (min (c 2) (c 3))
  let u := max (max (c 0) (c 1)) (max (c 2) (c 3))
  have hl (i : Fin 4) : l ≤ c i := by fin_cases i <;> simp [l]
  have hu (i : Fin 4) : c i ≤ u := by fin_cases i <;> simp [u]
  let g (h : ℝ) := ∑ i, w i*dualGradient q ((c i-h)/2)
  have hc : Continuous g := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_dualGradient hq).comp
      ((continuous_const.sub continuous_id).div_const 2))
  have hgL : 0 ≤ g l := Finset.sum_nonneg fun i _ => by
    have hi : 0 ≤ (c i-l)/2 := by linarith only [hl i]
    rw [dualGradient_of_nonneg hq hi]
    exact mul_nonneg (hw i) (Real.rpow_nonneg hi _)
  have hgU : g u ≤ 0 := Finset.sum_nonpos fun i _ => by
    have hi : (c i-u)/2 ≤ 0 := by linarith only [hu i]
    rw [dualGradient_of_nonpos hq hi]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) (neg_nonpos.mpr
      (Real.rpow_nonneg (neg_nonneg.mpr hi) _))
  have hz := intermediate_value_Icc' ((hl 0).trans (hu 0)) hc.continuousOn
    (show (0:ℝ) ∈ Icc (g u) (g l) from ⟨hgU,hgL⟩)
  obtain ⟨h,_,hh⟩ := hz
  exact ⟨h,hh⟩

private theorem scalar_pairing {q : ℝ} (hq : 1 < q) (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) (h : ℝ)
    (bal : ∑ i, w i*dualGradient q ((signCenters (x 0) (x 1) (x 2) i-h)/2) = 0) :
    let d (i : Fin 4) := (signCenters (x 0) (x 1) (x 2) i-h)/2
    let f (i : Fin 4) := w i*dualGradient q (d i)
    (∑ i, w i*moment q (d i)) = ∑ j : Fin 3, (f 0 + f j.succ)*x j := by
  intro d f
  have hf : f 0+f 1+f 2+f 3=0 := by rw [Fin.sum_univ_four] at bal; exact bal
  have hterm (i : Fin 4) : w i*moment q (d i) = d i*f i := by
    rw [← dualGradient_mul hq]
    dsimp only [f]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_four,Fin.sum_univ_three]
  change ((x 0+x 1+x 2-h)/2)*f 0+((x 0-x 1-x 2-h)/2)*f 1+
      ((-x 0+x 1-x 2-h)/2)*f 2+((-x 0-x 1+x 2-h)/2)*f 3 =
      (f 0+f 1)*x 0+(f 0+f 2)*x 1+(f 0+f 3)*x 2
  linear_combination (-(x 0+x 1+x 2+h)/2)*hf

private theorem balanced_pairs {ι : Type} [Fintype ι] {p K : ℝ} (k : 1 ≤ K)
    (realBound : HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) K)
    (f : Fin 4 → ι → ℝ) (bal : f 0+f 1+f 2+f 3=0) :
    (∑ j : Fin 3, lpNorm p (f 0 + f j.succ)) ≤
      ∑ i, (if i = 0 then 1/K else 2-1/K)*lpNorm p (f i) := by
  have neg (x : ι → ℝ) : lpNorm p (-x) = lpNorm p x := by simp [lpNorm]
  have h := realBound (f 1) (f 2) (f 3)
  unfold tripleGap pairGapSum pairGap at h
  rw [show f 1 + f 2 + f 3 = -f 0 by linear_combination (norm := module) bal,
      show f 1 + f 2 = -(f 0 + f 3) by linear_combination (norm := module) bal,
      show f 1 + f 3 = -(f 0 + f 2) by linear_combination (norm := module) bal,
      show f 2 + f 3 = -(f 0 + f 1) by linear_combination (norm := module) bal,
      neg,neg,neg,neg] at h
  rw [Fin.sum_univ_three,Fin.sum_univ_four]
  simp only [if_true, if_neg (show (1:Fin 4) ≠ 0 by decide), if_neg (show (2:Fin 4) ≠ 0 by decide), if_neg (show (3:Fin 4) ≠ 0 by decide), show (0:Fin 3).succ=(1:Fin 4) by decide, show (1:Fin 3).succ=(2:Fin 4) by decide, show (2:Fin 3).succ=(3:Fin 4) by decide]
  have kp : 0 < K := by linarith only [k]
  field_simp
  linarith only [h]

private theorem rp_scale {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (x : ℝ) :
    |t^(1/r)*x|^r = t*|x|^r := by
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg ht _),Real.mul_rpow
    (Real.rpow_nonneg ht _) (abs_nonneg _),← Real.rpow_mul ht,one_div_mul_cancel hr.ne',
    Real.rpow_one]

private theorem weighted_holder {p q : ℝ} (pq : p.HolderConjugate q)
    (w c B : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (hB : ∀ i, 0 ≤ B i) :
    (∑ i, c i*(w i*(B i)^(1/p))) ≤
      (∑ i, w i*(c i)^q)^(1/q)*(∑ i, w i*B i)^(1/p) := by
  let a (i : Fin 4) := w i ^ (1/q)*c i
  let b (i : Fin 4) := w i ^ (1/p)*B i ^ (1/p)
  have prod (i : Fin 4) : a i*b i = c i*(w i*B i^(1/p)) := by
    have ident : w i^(1/q)*w i^(1/p) = w i := by
      by_cases h : w i=0
      · rw [h,Real.zero_rpow (one_div_ne_zero pq.pos.ne'),mul_zero]
      rw [← Real.rpow_add ((hw i).lt_of_ne (Ne.symm h)),one_div,one_div,add_comm,
        pq.inv_add_inv_eq_one,Real.rpow_one]
    dsimp [a,b]
    linear_combination (c i*B i^(1/p))*ident
  have qa (i : Fin 4) : |a i|^q = w i*(c i)^q := by
    unfold a
    rw [rp_scale pq.symm.pos (hw i),abs_of_nonneg (hc i)]
  have pb (i : Fin 4) : |b i|^p = w i*B i := by
    unfold b
    rw [rp_scale pq.pos (hw i),abs_of_nonneg (Real.rpow_nonneg (hB i) _),
        ← Real.rpow_mul (hB i),one_div_mul_cancel pq.pos.ne',Real.rpow_one]
  have h := Real.inner_le_Lp_mul_Lq Finset.univ a b pq.symm
  simpa only [prod,qa,pb] using h

private theorem aggregate {ι : Type} [Fintype ι] {p q K : ℝ} (pq : p.HolderConjugate q)
    (k : 1 ≤ K) (realBound : HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) K)
    (w B : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hB : ∀ i, 0 ≤ B i)
    (f : Fin 4 → ι → ℝ) (bal : f 0+f 1+f 2+f 3=0)
    (power : ∀ i, lpNorm p (f i) = w i*(B i)^(1/p))
    (X : Fin 3 → ι → ℝ)
    (pair : (∑ i,w i*B i) = ∑ j : Fin 3, ∑ l, (f 0 + f j.succ) l*X j l) :
    let cap := ∑ i, w i * (if i = 0 then 1/K else 2-1/K)^q
    ∃ j, (∑ i,w i*B i) ≤ cap * ∑ l, |X j l|^q := by
  intro cap
  let c (i : Fin 4) := if i=0 then 1/K else 2-1/K
  let U := ∑ i,w i*B i
  let V (j : Fin 3) := ∑ l, |X j l|^q
  have hc (i : Fin 4) : 0 ≤ c i := by
    have kp : 0 < K := by linarith only [k]
    dsimp only [c]
    split
    · positivity
    linarith only [one_div_le_one_div_of_le zero_lt_one k]
  have hn : 0 ≤ cap := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hc i) _)
  have vn (j) : 0 ≤ V j := Finset.sum_nonneg fun l _ => Real.rpow_nonneg (abs_nonneg _) _
  obtain ⟨j,_,maxj⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
  have sumUpper : (∑ m : Fin 3, lpNorm p (f 0 + f m.succ)) ≤ cap^(1/q)*U^(1/p) := by
    apply (balanced_pairs k realBound f bal).trans
    simp_rw [power]
    exact weighted_holder pq w c B hw hc hB
  have bound : U ≤ (cap*V j)^(1/q)*U^(1/p) := calc
    U = ∑ m : Fin 3, ∑ l, (f 0+f m.succ) l*X m l := pair
    _ ≤ ∑ m : Fin 3, lpNorm p (f 0 + f m.succ)*(V j)^(1/q) := by
      apply Finset.sum_le_sum
      intro m _
      have h := Real.inner_le_Lp_mul_Lq Finset.univ (f 0 + f m.succ) (X m) pq
      apply h.trans
      simp only [lpNorm, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vn m) (maxj m (Finset.mem_univ _))
        (one_div_nonneg.mpr pq.symm.pos.le))
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
    _ = (∑ m : Fin 3, lpNorm p (f 0 + f m.succ))*(V j)^(1/q) := (Finset.sum_mul _ _ _).symm
    _ ≤ cap^(1/q)*U^(1/p)*(V j)^(1/q) :=
        mul_le_mul_of_nonneg_right sumUpper (Real.rpow_nonneg (vn j) _)
    _ = _ := by rw [Real.mul_rpow hn (vn j)]; ring
  refine ⟨j, ?_⟩
  change U ≤ cap*V j
  by_cases hu : U ≤ 0
  · exact hu.trans (mul_nonneg hn (vn j))
  have hu' := lt_of_not_ge hu
  have ident : U^(1/q)*U^(1/p)=U := by
    rw [← Real.rpow_add hu',one_div,one_div,add_comm,pq.inv_add_inv_eq_one,Real.rpow_one]
  have h := le_of_mul_le_mul_right (ident.le.trans bound) (Real.rpow_pos_of_pos hu' (1/p))
  exact (Real.rpow_le_rpow_iff hu'.le (mul_nonneg hn (vn j)) (one_div_pos.mpr pq.symm.pos)).mp h

private theorem scale_ident {p q t : ℝ} (pq : p.HolderConjugate q) (ht : 0 ≤ t) :
    t^(1/p)*t^(1/q)=t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (one_div_ne_zero pq.pos.ne'),zero_mul]
  rw [← Real.rpow_add h,one_div,one_div,pq.inv_add_inv_eq_one,Real.rpow_one]

private theorem prices_test {ι : Type} [Fintype ι] {p q K : ℝ} (pq : p.HolderConjugate q)
    (k : 1 ≤ K) (realBound : HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) K)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (t : ι → ℝ) (x : ι → Fin 3 → ℝ) (ht : ∀ l, 0 ≤ t l) (h : ι → ℝ)
    (bal : ∀ l, ∑ i, w i*dualGradient q
      ((signCenters (x l 0) (x l 1) (x l 2) i-h l)/2) = 0) :
    let cap := ∑ i, w i * (if i = 0 then 1/K else 2-1/K)^q
    ∃ j, 0 ≤ ∑ l, t l*(cap*moment q (x l j) -
      ∑ i, w i*moment q ((signCenters (x l 0) (x l 1) (x l 2) i-h l)/2)) := by
  intro cap
  let d (l : ι) (i : Fin 4) := (signCenters (x l 0) (x l 1) (x l 2) i-h l)/2
  let g (l : ι) (i : Fin 4) := w i*dualGradient q (d l i)
  let f (i : Fin 4) (l : ι) := t l^(1/p) * g l i
  let X (j : Fin 3) (l : ι) := t l^(1/q)*x l j
  let B (i : Fin 4) := ∑ l, t l*moment q (d l i)
  have hB (i) : 0 ≤ B i := Finset.sum_nonneg fun l _ =>
    mul_nonneg (ht l) (Real.rpow_nonneg (abs_nonneg _) _)
  have hf : f 0+f 1+f 2+f 3=0 := by
    ext l
    have b : ∑ i, g l i = 0 := bal l
    rw [Fin.sum_univ_four] at b
    simp only [Pi.add_apply,Pi.zero_apply,f,←mul_add,b,mul_zero]
  have power (i) : lpNorm p (f i) = w i*(B i)^(1/p) := by
    have formula (l) : ‖f i l‖^p = w i^p*(t l*moment q (d l i)) := by
      rw [Real.norm_eq_abs]
      dsimp only [f,g,moment]
      rw [rp_scale pq.pos (ht l),abs_mul,abs_of_nonneg (hw i),abs_dualGradient pq.symm.lt,
        Real.mul_rpow (hw i) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _),pq.symm.sub_one_mul_conj]
      ring
    have hp : (w i ^ p) ^ (1/p) = w i := by
      rw [← Real.rpow_mul (hw i),mul_one_div_cancel pq.pos.ne',Real.rpow_one]
    simp only [lpNorm,formula,← Finset.mul_sum]
    exact (Real.mul_rpow (Real.rpow_nonneg (hw i) p) (hB i)).trans (by rw [hp])
  have swap : (∑ i, w i * B i) = ∑ l, t l * ∑ i, w i * moment q (d l i) := by
    unfold B
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  have pair : (∑ i,w i*B i) = ∑ j : Fin 3, ∑ l, (f 0 + f j.succ) l*X j l := by
    rw [swap,Finset.sum_comm (f := fun j : Fin 3 => fun l => (f 0+f j.succ) l * X j l)]
    apply Finset.sum_congr rfl
    intro l _
    have sc : (∑ i, w i*moment q (d l i)) = ∑ j : Fin 3, (g l 0 + g l j.succ)*x l j :=
      scalar_pairing pq.symm.lt w (x l) (h l) (bal l)
    rw [sc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply,f,X]
    linear_combination -((g l 0+g l j.succ)*x l j)*scale_ident pq (ht l)
  obtain ⟨j,hj⟩ := aggregate pq k realBound w B hw hB f hf power X pair
  refine ⟨j,?_⟩
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [sub_nonneg,←show (∑ i,w i*B i) = ∑ l,t l*∑ i,w i * moment q (d l i) from swap]
  apply hj.trans
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro l _
  change cap*|t l^(1/q)*x l j|^q = t l*(cap*|x l j|^q)
  rw [rp_scale pq.symm.pos (ht l)]
  ring

/-- The same three prices work on every scalar ray, including when some row weights vanish. -/
theorem reverse_budget {p q K : ℝ} (pq : p.HolderConjugate q) (k : 1 ≤ K)
    (realBound : ∀ (ι : Type) [Fintype ι], HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) K)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1) :
    ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧
      (∑ j, α j) ≤ w 0*(1/K)^q + (1-w 0)*(2-1/K)^q ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        let c : Fin 4 → ℝ := ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
        (∑ i,w i*|(c i-h)/2|^q) ≤ ∑ j,α j*|x j|^q := by
  classical
  let cap := ∑ i, w i * (if i = 0 then 1/K else 2-1/K)^q
  have capEq : cap = w 0*(1/K)^q + (1-w 0)*(2-1/K)^q := by
    unfold cap
    rw [Fin.sum_univ_four] at sum ⊢
    simp only [if_true, if_neg (show (1:Fin 4) ≠ 0 by decide),
      if_neg (show (2:Fin 4) ≠ 0 by decide), if_neg (show (3:Fin 4) ≠ 0 by decide)]
    linear_combination (2-1/K)^q*sum
  have capNN : 0 ≤ cap := by
    have pos : 0 < K := lt_of_lt_of_le zero_lt_one k
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg ?_ _)
    split
    · positivity
    linarith only [one_div_le_one_div_of_le zero_lt_one k]
  let c (x : Fin 3 → ℝ) := signCenters (x 0) (x 1) (x 2)
  have centered (x : Fin 3 → ℝ) : ∃ h : ℝ, (x = 0 → h = 0) ∧
      ∑ i,w i*dualGradient q ((c x i-h)/2) = 0 := by
    by_cases hx : x = 0
    · subst x
      refine ⟨0,fun _ => rfl,?_⟩
      have z (i) : c 0 i = 0 := by fin_cases i <;> simp [c,signCenters]
      simp [z,dualGradient]
    obtain ⟨h,hh⟩ := balancing_center pq.symm.lt w (c x) hw
    exact ⟨h,fun he => (hx he).elim,hh⟩
  choose h hz hb using centered
  let D (x : Fin 3 → ℝ) := ∑ i, w i*moment q ((c x i-h x)/2)
  let pay (x : Fin 3 → ℝ) (j : Fin 3) := cap*moment q (x j) - D x
  have zero : pay 0 = 0 := by
    have z (i) : c 0 i = 0 := by fin_cases i <;> simp [c,signCenters]
    ext j
    simp [pay,D,moment,z,hz 0 rfl,Real.zero_rpow pq.symm.pos.ne']
  obtain ⟨a,ha,hs,he⟩ := prices pay ⟨0,zero⟩ (fun ι _ t x ht =>
    prices_test pq k (realBound ι) w hw t x ht (fun l => h (x l)) (fun l => hb (x l)))
  refine ⟨fun j => a j * cap,fun j => mul_nonneg (ha j) capNN,?_,?_⟩
  · rw [←Finset.sum_mul,hs,one_mul,capEq]
  intro x
  refine ⟨h x,?_⟩
  have bound := he x
  simp only [pay,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,sub_nonneg] at bound
  change D x ≤ ∑ j,a j*cap*moment q (x j)
  simpa only [mul_assoc] using bound

end HlawkaBudgetReverse

theorem solution {p K : ℝ} (hp : 1 < p) (k : 1 ≤ K)
    (realThree : HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) K)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1) :
    let q := p/(p-1)
    ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧
      (∑ j, α j) ≤ w 0*(1/K)^q + (1-w 0)*(2-1/K)^q ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        let c : Fin 4 → ℝ := ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
        (∑ i,w i*|(c i-h)/2|^q) ≤ ∑ j,α j*|x j|^q := by
  have dual : p.HolderConjugate (p/(p-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  exact HlawkaBudgetReverse.reverse_budget dual k
    (fun ι _ => real_bound_of_fin_three hp (by linarith only [k]) realThree) w hw sum

#print axioms solution
