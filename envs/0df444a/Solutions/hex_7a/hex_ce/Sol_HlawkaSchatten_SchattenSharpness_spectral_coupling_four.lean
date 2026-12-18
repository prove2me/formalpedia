-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.spectral_coupling_four
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-18T00:09:23.998487+00:00
-- url     : https://prove2.me/submissions/37b55b7d-d97a-4bc9-955f-08f93bdf4e25

import Definitions.hex_75.hex_e3.Def_HlawkaSchatten_SchattenNorm
import Theorems.hex_5b.hex_15.Thm_HlawkaSchatten_SchattenSharpness_schatten_column_support
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Real Schatten specialization of Kumar and Meka, arXiv:2611.33774, Theorem 9.
The spectral cutoffs are advanced on arbitrary dyadic intervals. A uniform
quadratic error estimate replaces the need to partition at spectral points.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open HlawkaSchatten
open scoped RealInnerProductSpace
namespace HlawkaSchatten.SchattenSharpness

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "I" => Fin (Module.finrank ℝ H)
local notation "ON" => OrthonormalBasis I ℝ H
local notation "Op" => H →ₗ[ℝ] H


private noncomputable def kdiag (u : ON) (x : I → ℝ) : Op :=
  ∑ i, ((innerₗ H) (u i)).smulRight (x i • u i)

private theorem kdiag_at (u : ON) (x : I → ℝ) (z : H) :
    kdiag u x z = ∑ i, ⟪u i,z⟫ • (x i • u i) := by
  simp only [kdiag, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rfl

private theorem kdiag_symm (u : ON) (x : I → ℝ) : (kdiag u x).IsSymmetric := by
  intro z w
  simp only [kdiag_at,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm z (u i)]
  ring

private theorem kdiag_basis (u : ON) (x : I → ℝ) (i : I) :
    kdiag u x (u i) = x i • u i := by
  simp [kdiag_at,u.inner_eq_ite,ite_smul]

private theorem kdiag_eq (u : ON) (x : I → ℝ) (A : Op)
    (ha : ∀ i, A (u i) = x i • u i) : kdiag u x = A := by
  ext z
  conv_rhs => rw [← u.sum_repr z]
  simp only [kdiag_at,map_sum,map_smul,ha,u.repr_apply_apply]

private theorem kdiag_inner (u : ON) (x : I → ℝ) (z : H) :
    ⟪z,kdiag u x z⟫ = ∑ i, ⟪u i,z⟫^2 * x i := by
  simp only [kdiag_at,inner_sum,real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm z (u i)]
  ring

private theorem kdiag_shift (u : ON) (x : I → ℝ) (c : ℝ) :
    kdiag u (fun i => x i - c) = kdiag u x - c • LinearMap.id := by
  apply kdiag_eq
  intro i
  simp [kdiag_basis, sub_smul]

private theorem kdiag_normsq (u : ON) (x : I → ℝ) (z : H) :
    ‖kdiag u x z‖ ^ 2 = ∑ i, ⟪u i,z⟫ ^ 2 * (x i) ^ 2 := by
  rw [← u.sum_sq_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← kdiag_symm u x (u i) z, kdiag_basis,real_inner_smul_left]
  ring

private theorem kspec [FiniteDimensional ℝ H] (A : Op) (ha : A.IsSymmetric) :
    ∃ (u : ON) (x : I → ℝ), kdiag u x = A :=
  ⟨ha.eigenvectorBasis rfl, ha.eigenvalues rfl, kdiag_eq _ _ _ (ha.apply_eigenvectorBasis rfl)⟩


private theorem kpow_half {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    (x^2) ^ (p/2) = x^p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num
  ring_nf

end
theorem spectral_norm_four (p : ℝ) (hp : 4 ≤ p) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A : H →ₗ[ℝ] H) (u : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (x : Fin (Module.finrank ℝ H) → ℝ) (ha : ∀ i, A (u i) = x i • u i) :
    schattenPNorm p A = (∑ i, |x i| ^ p) ^ (1/p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨dom, rep⟩ := schatten_column_support p (by linarith) H
  refine le_antisymm ?_ ?_
  · obtain ⟨b,f,hf,eq⟩ := rep A
    refine (eq.symm.trans_le (hf A)).trans ?_
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _ (one_div_pos.mpr hp0).le
    let w := fun i j => ⟪u j,b i⟫ ^ 2
    have rows (i) : ∑ j, w i j = 1 := by simp [w,u.sum_sq_inner_right]
    have cols (j) : ∑ i, w i j = 1 := by simp [w,b.sum_sq_inner_left]
    have point (i) : ‖A (b i)‖^p ≤ ∑ j, w i j * |x j| ^ p := by
      have je := (convexOn_rpow (show 1 ≤ p/2 by linarith)).map_sum_le
        (p := fun j => |x j|^2) (fun j _ => show 0 ≤ w i j from sq_nonneg _)
        (rows i) (fun j _ => Set.mem_Ici.mpr (sq_nonneg _))
      simp only [smul_eq_mul,kpow_half (abs_nonneg _)] at je
      simp only [sq_abs] at je
      rw [← kpow_half (norm_nonneg _) p, ← kdiag_eq u x A ha, kdiag_normsq]
      exact je
    refine (Finset.sum_le_sum fun i _ => point i).trans_eq ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,cols,one_mul]
  · simpa only [ha,norm_smul, Real.norm_eq_abs,u.norm_eq_one,mul_one] using dom u A

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "I" => Fin (Module.finrank ℝ H)
local notation "ON" => OrthonormalBasis I ℝ H
local notation "Op" => H →ₗ[ℝ] H


private theorem ktangent (x y : ℝ) :
    (max x 0)^3 - (max y 0)^3 ≤ 3*(max x 0)^2*(x-y) := by
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx]
    linarith only [pow_nonneg (show 0 ≤ max y 0 from le_max_right _ _) 3]
  · rw [max_eq_left hx]
    have h := mul_nonneg (sq_nonneg (x - max y 0))
      (add_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hx) (le_max_right y 0))
    linarith only [h,mul_le_mul_of_nonneg_left (le_max_left y 0) (sq_nonneg x)]

private theorem kcompare (u v : ON) (a b : I → ℝ) :
    (∑ i, (max (a i) 0)^3) - (∑ j, (max (b j) 0)^3) ≤
    ∑ i, 3*(max (a i) 0)^2 * ⟪u i, (kdiag u a - kdiag v b) (u i)⟫ := by
  let w := fun i j => ⟪v j,u i⟫ ^ 2
  have row (i) : ∑ j, w i j = 1 := by simp [w,v.sum_sq_inner_right]
  have col (j) : ∑ i, w i j = 1 := by simp [w,u.sum_sq_inner_left]
  have mass : ∑ j, (max (b j) 0)^3 =
      ∑ i, ∑ j, w i j * (max (b j) 0)^3 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,col,one_mul]
  rw [mass,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [LinearMap.sub_apply,inner_sub_right,kdiag_basis,real_inner_smul_right,
      real_inner_self_eq_norm_sq,u.norm_eq_one,one_pow,mul_one,kdiag_inner]
  have s := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (ktangent (a i) (b j)) (show 0 ≤ w i j from sq_nonneg _)
  simp only [mul_sub,Finset.sum_sub_distrib] at s
  simp_rw [← Finset.sum_mul,row,one_mul] at s
  change (max (a i) 0)^3 - ∑ j, w i j * (max (b j) 0)^3 ≤
       3*(max (a i) 0)^2 * (a i - ∑ j, w i j * b j)
  rw [mul_sub,Finset.mul_sum]
  refine s.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring


private theorem kgradient (E U V : ON) (a x y r s : I → ℝ)
    (xle : ∀ i, r i ≤ x i) (yle : ∀ i, s i ≤ y i)
    (h : kdiag E a = kdiag U x - kdiag V y) :
    (∑ k, 3*(max (a k) 0)^2 * ⟪E k,(kdiag E a - (kdiag U r - kdiag V s)) (E k)⟫)
      ≤ ∑ i, 3*(x i-r i)*‖kdiag E a (U i)‖^2 := by
  have point (k : I) :
      ⟪E k,(kdiag E a - (kdiag U r - kdiag V s)) (E k)⟫ ≤
      ∑ i, ⟪U i,E k⟫^2*(x i-r i) := by
    rw [h]
    simp only [LinearMap.sub_apply,inner_sub_right,kdiag_inner,mul_sub,Finset.sum_sub_distrib]
    have le := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (yle j) (sq_nonneg ⟪V j,E k⟫)
    linarith only [le]
  have cols (i) :
      (∑ k, 3*(max (a k) 0)^2 * (⟪U i,E k⟫^2*(x i-r i))) ≤
      3*(x i-r i)*‖kdiag E a (U i)‖^2 := by
    rw [kdiag_normsq,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have sq : (max (a k) 0)^2 ≤ a k ^2 := by
      rcases le_total (a k) 0 with z|z
      · rw [max_eq_right z,zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      · rw [max_eq_left z]
    rw [real_inner_comm (E k) (U i)]
    linarith only [mul_le_mul_of_nonneg_right sq
      (mul_nonneg (sq_nonneg ⟪E k,U i⟫) (sub_nonneg.mpr (xle i)))]
  refine (Finset.sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_left (point k) (show 0 ≤ 3*(max (a k) 0)^2 by positivity))).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => cols i

private theorem kexpand (u v : ON) (x y : I → ℝ) (i : I) :
    ‖(kdiag u x-kdiag v y) (u i)‖^2 =
      ∑ j, ⟪u i,v j⟫^2 * (x i-y j)^2 := by
  rw [← v.sum_sq_inner_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.sub_apply,inner_sub_left,kdiag_basis,kdiag_symm v y (u i) (v j),
    kdiag_basis,real_inner_smul_right,real_inner_smul_left]
  ring



private theorem cubic_cap_step (x y s t M : ℝ)
    (hs : s ≤ t) (hM : t - s ≤ M) (hd : |x-y| ≤ M) :
    3 * (min x t - min x s) * (min x t - min y t)^2 ≤
      (max (min x t - min y t) 0)^3 - (max (min x s - min y s) 0)^3 + 3*M*(t-s)^2 := by
  have hM0 := le_trans (sub_nonneg.mpr hs) hM
  have hgap := (abs_le.mp hd).2
  have herr : 0 ≤ 3*M*(t-s)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  by_cases hx : x ≤ s
  · rw [min_eq_left hx, min_eq_left (hx.trans hs), sub_self, mul_zero, zero_mul]
    rcases le_total y s with hy|hy
    · rw [min_eq_left hy, min_eq_left (hy.trans hs), sub_self,zero_add]
      exact herr
    · rw [min_eq_right hy, max_eq_right (sub_nonpos.mpr hx),
        max_eq_right (sub_nonpos.mpr (le_min (hx.trans hy) (hx.trans hs)))]
      linarith only [herr]
  have hxs : s ≤ x := le_of_not_ge hx
  have hl : s ≤ min x t := le_min hxs hs
  have hu : min x t ≤ t := min_le_right _ _
  rw [min_eq_right hxs]
  by_cases hy : y ≤ s
  · rw [min_eq_left hy, min_eq_left (hy.trans hs),
      max_eq_left (sub_nonneg.mpr (hy.trans hl)), max_eq_left (sub_nonneg.mpr hy)]
    have h1 : min x t - y ≤ M := by linarith only [min_le_left x t,hgap]
    have h2 : (min x t - s)^2 ≤ (t-s)^2 := by
      exact pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_right hu s) 2
    have h3 : 0 ≤ (min x t - s)^3 := pow_nonneg (sub_nonneg.mpr hl) _
    linarith only [h3, mul_le_mul_of_nonneg_right h1 (sq_nonneg (min x t-s)),
      mul_le_mul_of_nonneg_left h2 hM0]
  have hys : s ≤ y := le_of_not_ge hy
  rw [min_eq_right hys,sub_self,max_self]
  have hm := le_min hys hs
  have h2 : (min x t - min y t)^2 ≤ (t-s)^2 := by
    rw [← sq_abs (min x t - min y t)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith only [hl,min_le_right y t],by linarith only [hu,hm]⟩
  have h3 : 0 ≤ (max (min x t - min y t) 0)^3 := pow_nonneg (le_max_right _ _) _
  have h4 : min x t - s ≤ M := (sub_le_sub_right hu s).trans hM
  linarith only [h3, mul_le_mul_of_nonneg_right h4 (sq_nonneg (min x t-min y t)),
    mul_le_mul_of_nonneg_left h2 hM0]



private theorem ksmall (f : ℝ → ℝ) (L R C : ℝ) (hLR : L ≤ R)
    (step : ∀ s t, L ≤ s → s ≤ t → t ≤ R → f t - f s ≤ C * (t-s)^2) :
    f R ≤ f L := by
  have bound (n : ℕ) : ∀ s t, L ≤ s → s ≤ t → t ≤ R →
      (2:ℝ)^n * (f t - f s) ≤ C * (t-s)^2 := by
    induction n with
    | zero => simpa using step
    | succ n ih =>
      intro s t ls st tr
      have l := ih s ((s+t)/2) ls (by linarith) (by linarith)
      have r := ih ((s+t)/2) t (by linarith) (by linarith) tr
      rw [pow_succ]
      linarith only [l,r]
  by_contra! bad
  have pos : 0 < f R - f L := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C * (R-L)^2/(f R - f L))
    (show (1:ℝ) < 2 by norm_num)
  exact (not_le.mpr ((div_lt_iff₀ pos).mp hn)) (bound n L R le_rfl hLR le_rfl)

private theorem kstep (u v e e' : ON) (x y a b : I → ℝ)
    (s t M : ℝ) (hst : s ≤ t) (hM : t-s ≤ M) (hd : ∀ i j, |x i-y j| ≤ M)
    (ha : kdiag e a = kdiag u (fun i => min (x i) t) - kdiag v (fun j => min (y j) t))
    (hb : kdiag e' b = kdiag u (fun i => min (x i) s) - kdiag v (fun j => min (y j) s)) :
    ((∑ k, (max (a k) 0)^3) - ∑ i, ∑ j, ⟪u i,v j⟫^2 * (max (min (x i) t-min (y j) t) 0)^3)
    - ((∑ k, (max (b k) 0)^3) - ∑ i, ∑ j, ⟪u i,v j⟫^2 * (max (min (x i) s-min (y j) s) 0)^3)
    ≤ (∑ i, ∑ j, ⟪u i,v j⟫^2 * (3*M)) * (t-s)^2 := by
  have c := kcompare e e' a b
  rw [hb] at c
  have d := kgradient e u v a (fun i => min (x i) t) (fun j => min (y j) t)
    (fun i => min (x i) s) (fun j => min (y j) s)
    (fun _ => min_le_min le_rfl hst) (fun _ => min_le_min le_rfl hst) ha
  have r := c.trans d
  simp_rw [ha,kexpand] at r
  have s1 : (∑ i, 3*(min (x i) t-min (x i) s) *
      ∑ j, ⟪u i,v j⟫^2 * (min (x i) t-min (y j) t)^2) ≤
      (∑ i, ∑ j, ⟪u i,v j⟫^2 * (max (min (x i) t-min (y j) t) 0)^3) -
      (∑ i, ∑ j, ⟪u i,v j⟫^2 * (max (min (x i) s-min (y j) s) 0)^3) +
      (∑ i, ∑ j, ⟪u i,v j⟫^2 * (3*M)) * (t-s)^2 := by
    simp_rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (cubic_cap_step (x i) (y j) s t M hst hM
      (hd i j)) (sq_nonneg ⟪u i,v j⟫)]
  linarith only [r,s1]


variable [FiniteDimensional ℝ H]
private theorem kcubic (u v w : ON) (x y z : I → ℝ)
    (h : kdiag w z = kdiag u x - kdiag v y) :
    (∑ k, (max (z k) 0)^3) ≤ ∑ i, ∑ j, ⟪u i,v j⟫^2 * (max (x i-y j) 0)^3 := by
  classical
  let D := ((Set.finite_range x).union (Set.finite_range y) |>.insert (0:ℝ))
  obtain ⟨R,hR⟩ := D.bddAbove
  obtain ⟨L,hL⟩ := D.bddBelow
  have lr : L ≤ R := (hL (Set.mem_insert _ _)).trans (hR (Set.mem_insert _ _))
  have xlo (i) : L ≤ x i := hL (Set.mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩))
  have xhi (i) : x i ≤ R := hR (Set.mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩))
  have ylo (i) : L ≤ y i := hL (Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))
  have yhi (i) : y i ≤ R := hR (Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))
  have spec (t : ℝ) := kspec _
    ((kdiag_symm u (fun i => min (x i) t)).sub (kdiag_symm v (fun i => min (y i) t)))
  choose e a ha using spec
  let F (t : ℝ) := (∑ k, (max (a t k) 0)^3) -
    ∑ i, ∑ j, ⟪u i,v j⟫^2 * (max (min (x i) t - min (y j) t) 0)^3
  have comp : F R ≤ F L := by
    apply ksmall F L R (∑ i, ∑ j, ⟪u i,v j⟫^2 * (3*(R-L))) lr
    intro s t ls st tr
    exact kstep u v (e t) (e s) x y (a t) (a s) s t (R-L) st (by linarith only [ls,tr])
      (fun i j => abs_le.mpr ⟨by linarith only [xlo i,yhi j],by linarith only [xhi i,ylo j]⟩)
      (ha t) (ha s)
  have const (v : ON) : kdiag v (fun _ => L) = L • LinearMap.id :=
    kdiag_eq v _ _ (by intro i; rfl)
  have init : kdiag (e L) (a L) = 0 := by
    simpa only [min_eq_right (xlo _),min_eq_right (ylo _),const,sub_self] using ha L
  have zero (k) : a L k = 0 := by
    have eval := kdiag_basis (e L) (a L) k
    rw [init,LinearMap.zero_apply] at eval
    exact (smul_eq_zero.mp eval.symm).resolve_right ((e L).orthonormal.ne_zero k)
  have last : kdiag (e R) (a R) = kdiag w z := by
    rw [h]
    simpa only [min_eq_left (xhi _),min_eq_left (yhi _)] using ha R
  have cmp := kcompare w (e R) z (a R)
  rw [last,sub_self] at cmp
  simp only [LinearMap.zero_apply,inner_zero_right,mul_zero,Finset.sum_const_zero] at cmp
  simp only [F,min_eq_left (xhi _),min_eq_left (yhi _),zero,min_eq_right (xlo _),
    min_eq_right (ylo _),sub_self,max_self,zero_pow (by decide : 3≠0),mul_zero,
    Finset.sum_const_zero] at comp
  exact (sub_nonpos.mp cmp).trans (sub_nonpos.mp comp)



open MeasureTheory

private noncomputable def cpKernel (p x t : ℝ) := t^(p-4) * (max (x-t) 0)^(3:ℕ)

private theorem cpContinuous {p : ℝ} (hp : 4 ≤ p) (x : ℝ) :
    Continuous (cpKernel p x) :=
  (Real.continuous_rpow_const (sub_nonneg.mpr hp)).mul
    (((continuous_const.sub continuous_id).max continuous_const).pow _)

private theorem cpPositive {p : ℝ} (hp : 4 ≤ p) :
    0 < ∫ t in (0:ℝ)..1, cpKernel p 1 t := by
  apply intervalIntegral.integral_pos zero_lt_one (cpContinuous hp 1).continuousOn
  · intro t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (pow_nonneg (le_max_right _ _) _)
  · refine ⟨1/2, ⟨by norm_num,by norm_num⟩, ?_⟩
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1-1/2) (le_max_left _ _)) _)

private theorem cpScaled {p x M : ℝ} (hp : 4 ≤ p) (hm : 0 ≤ M) (hx : x ≤ M) :
    (∫ t in (0:ℝ)..M, cpKernel p x t) = (max x 0)^p * ∫ t in (0:ℝ)..1, cpKernel p 1 t := by
  have zero_above {a : ℝ} (ha : x ≤ a) (haM : a ≤ M) :
      (∫ t in a..M, cpKernel p x t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := M) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le haM] at ht
    simp [cpKernel, max_eq_right (sub_nonpos.mpr (ha.trans ht.1))]
  rcases le_or_gt x 0 with h|h
  · rw [zero_above h hm,max_eq_right h,Real.zero_rpow (by linarith : p ≠ 0),zero_mul]
  rw [max_eq_left h.le, ← intervalIntegral.integral_add_adjacent_intervals
    ((cpContinuous hp x).intervalIntegrable (μ := volume) 0 x)
    ((cpContinuous hp x).intervalIntegrable x M),zero_above le_rfl hx,add_zero]
  calc
    _ = x * ∫ t in (0:ℝ)..1, cpKernel p x (x*t) := by
      simpa only [smul_eq_mul,mul_zero,mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (cpKernel p x) x).symm
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hxpow : x^p = x^(p-4) * x^(4:ℕ) := by
        rw [← Real.rpow_natCast,← Real.rpow_add h]
        norm_num
      simp only [cpKernel]
      rw [Real.mul_rpow h.le ht.1, show x-x*t = x*(1-t) by ring,
        max_eq_left (mul_nonneg h.le (sub_nonneg.mpr ht.2)),
        max_eq_left (sub_nonneg.mpr ht.2),hxpow]
      ring

private theorem cubic_to_positive_power {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y w : κ → ℝ) (_hw : ∀ j, 0 ≤ w j)
    (p : ℝ) (hp : 4 ≤ p)
    (hyp : ∀ t : ℝ, (∑ i, (max (x i - t) 0)^ (3:ℕ)) ≤ ∑ j, w j * (max (y j - t) 0)^ (3:ℕ)) :
    (∑ i, (max (x i) 0)^p) ≤ ∑ j, w j * (max (y j) 0)^p := by
  have hp' : 4 ≤ p := by linarith
  obtain ⟨M, hM⟩ := ((Set.finite_range x).union (Set.finite_range y) |>.insert (0:ℝ)).bddAbove
  have hm : 0 ≤ M := hM (Set.mem_insert _ _)
  have hx (i : ι) : x i ≤ M := hM (Set.mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩))
  have hy (j : κ) : y j ≤ M := hM (Set.mem_insert_of_mem _ (Or.inr ⟨j,rfl⟩))
  have left (i : ι) := cpContinuous hp' (x i)
  have right (j : κ) : Continuous (fun t => w j * cpKernel p (y j) t) :=
    continuous_const.mul (cpContinuous hp' (y j))
  have h :
      (∫ t in (0:ℝ)..M, ∑ i, cpKernel p (x i) t) ≤
        (∫ t in (0:ℝ)..M, ∑ j, w j * cpKernel p (y j) t) := by
    apply intervalIntegral.integral_mono_on hm
    · exact (continuous_finsetSum _ (fun i _ => left i)).intervalIntegrable _ _
    · exact (continuous_finsetSum _ (fun j _ => right j)).intervalIntegrable _ _
    · intro t ht
      have key := mul_le_mul_of_nonneg_left (hyp t) (Real.rpow_nonneg ht.1 (p-4))
      simp only [Finset.mul_sum] at key
      unfold cpKernel
      exact key.trans_eq (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t => cpKernel p (x i) t) (fun i _ => (left i).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum
    (f := fun j t => w j * cpKernel p (y j) t) (fun j _ => (right j).intervalIntegrable _ _)] at h
  simp_rw [intervalIntegral.integral_const_mul, fun i => cpScaled hp' hm (hx i),
    fun j => cpScaled hp' hm (hy j), ← mul_assoc, ← Finset.sum_mul] at h
  exact le_of_mul_le_mul_right h (cpPositive hp')



omit [FiniteDimensional ℝ H] in
private theorem knegative (u : ON) (x : I → ℝ) :
    kdiag u (fun i => -x i) = -kdiag u x := by
  apply kdiag_eq
  intro i
  simp only [LinearMap.neg_apply,kdiag_basis,neg_smul]

private theorem kpositive (p : ℝ) (hp : 4 ≤ p) (u v e : ON) (x y z : I → ℝ)
    (h : kdiag e z = kdiag u x + kdiag v y) :
    (∑ k, (max (z k) 0)^p) ≤ ∑ i, ∑ j, ⟪u i,v j⟫^2 * (max (x i+y j) 0)^p := by
  let Y : (I × I) → ℝ := fun ij => x ij.1 + y ij.2
  let W : (I × I) → ℝ := fun ij => ⟪u ij.1,v ij.2⟫^2
  have cmp (t : ℝ) : (∑ k, (max (z k-t) 0)^3) ≤
      ∑ ij, W ij * (max (Y ij-t) 0)^3 := by
    have eq : kdiag e (fun i => z i - t) =
        kdiag u (fun i => x i - t) - kdiag v (fun i => -y i) := by
      rw [kdiag_shift,kdiag_shift,knegative,h,sub_neg_eq_add,add_sub_right_comm]
    rw [Fintype.sum_prod_type]
    simpa only [Y,W,sub_neg_eq_add,sub_add_eq_add_sub] using
      kcubic u v e (fun i => x i-t) (fun j => -y j) (fun k => z k-t) eq
  simpa only [Y,W,Fintype.sum_prod_type] using
    cubic_to_positive_power z Y W (fun _ => sq_nonneg _) p hp cmp

private theorem kabs (p : ℝ) (hp : 4 ≤ p) (t : ℝ) :
    |t|^p = (max t 0)^p + (max (-t) 0)^p := by
  have pn : p ≠ 0 := by linarith
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht,max_eq_left ht,max_eq_right (neg_nonpos.mpr ht),
      Real.zero_rpow pn,add_zero]
  · rw [abs_of_nonpos ht,max_eq_right ht,max_eq_left (neg_nonneg.mpr ht),
      Real.zero_rpow pn,zero_add]

private theorem ksum (p : ℝ) (hp : 4 ≤ p) (u v e : ON) (x y z : I → ℝ)
    (h : kdiag e z = kdiag u x + kdiag v y) :
    (∑ k, |z k|^p) ≤ ∑ i, ∑ j, ⟪u i,v j⟫^2 * |x i+y j|^p := by
  have neg := kpositive p hp u v e (fun i => -x i) (fun j => -y j) (fun k => -z k)
    (by rw [knegative,knegative,knegative,h,neg_add])
  simp only [← neg_add] at neg
  simp_rw [kabs p hp, mul_add, Finset.sum_add_distrib]
  exact add_le_add (kpositive p hp u v e x y z h) neg

end
end HlawkaSchatten.SchattenSharpness
open HlawkaSchatten.SchattenSharpness

theorem solution (p : ℝ) (hp : 4 ≤ p) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A B : H →ₗ[ℝ] H)
    (u v : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (x y : Fin (Module.finrank ℝ H) → ℝ)
    (ha : ∀ i, A (u i) = x i • u i) (hb : ∀ j, B (v j) = y j • v j) :
    schattenPNorm p (A+B) ≤ (∑ i, ∑ j, ⟪u i,v j⟫ ^ 2 * |x i + y j| ^ p) ^ (1/p) := by
  have ea := kdiag_eq u x A ha
  have eb := kdiag_eq v y B hb
  have symm : (A+B).IsSymmetric := by
    rw [← ea,← eb]
    exact (kdiag_symm u x).add (kdiag_symm v y)
  obtain ⟨e,z,h⟩ := kspec (A+B) symm
  have eig (i) : (A+B) (e i) = z i • e i := by rw [← h, kdiag_basis]
  rw [spectral_norm_four p hp H (A+B) e z eig]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (ksum p hp u v e x y z ?_) (one_div_pos.mpr (by linarith)).le
  rw [ea,eb,h]

