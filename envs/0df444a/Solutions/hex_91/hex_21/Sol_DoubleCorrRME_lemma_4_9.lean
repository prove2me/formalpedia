-- Prove2me | solution 1 for DoubleCorrRME.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T22:13:23.514934+00:00
-- url     : https://prove2.me/submissions/f7a3e67b-9a75-4973-bb52-4d5f52aead69

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic
import Definitions.hex_83.hex_52.Def_DoubleCorrRME_Model

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Dimension-free trimming from a single nonnegative weight certificate.
The same retained set works simultaneously for every direction. -/
theorem cg_robust_trim_weight_certificate {ι U : Type*} [Fintype ι]
    (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i) (f : U → ι → ℝ)
    (f0 : ∀ u i, 0 ≤ f u i) (vanish : ∀ u i, w i = 0 → f u i = 0)
    (M : ℝ) (Mpos : 0 < M) (Mdef : (Fintype.card ι : ℝ) = M)
    (γ : ℝ) (γ0 : 0 < γ) (γ1 : γ < 1 / 2)
    (S : ℝ) (S0 : 0 ≤ S) (total : ∑ i, w i ≤ S)
    (dual : ∀ u, ∑ i, f u i / w i ≤ S) :
    ∃ I : Finset ι, (1-γ)*M ≤ I.card ∧
      ∀ u, (I.card : ℝ)⁻¹ * ∑ i ∈ I, f u i ≤ 2 * (S / M)^2 / γ := by
  classical
  by_cases Sz : S = 0
  · have Z (i : ι) : w i = 0 := by
      have P := Finset.single_le_sum (f:=w) (fun j (_ : j ∈ Finset.univ) => w0 j)
        (Finset.mem_univ i)
      linarith [w0 i]
    refine ⟨Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ,Mdef]; nlinarith
    · intro u; simp [Sz,vanish u _ (Z _)]
  have Sp : 0 < S := lt_of_le_of_ne S0 (Ne.symm Sz)
  let t := S / (γ*M)
  have tp : 0 < t := by dsimp [t]; positivity
  let I := Finset.univ.filter (fun i => w i ≤ t)
  let B := Finset.univ \ I
  have Bweight : (B.card : ℝ)*t ≤ ∑ i ∈ B, w i := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have H := (Finset.mem_sdiff.mp hi).2
    exact (lt_of_not_ge (fun h => H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).le
  have Bcap : (B.card : ℝ) ≤ γ*M := by
    have K := Bweight.trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ B) (fun i _ _ => w0 i)).trans total)
    dsimp [t] at K
    have pos : 0 < γ*M := mul_pos γ0 Mpos
    rw [← mul_div_assoc, div_le_iff₀ pos] at K
    exact le_of_mul_le_mul_right (by simpa only [mul_comm S] using K) Sp
  have sub : I ⊆ (Finset.univ : Finset ι) := Finset.subset_univ _
  have split : (B.card : ℝ)+(I.card : ℝ)=M := by
    have C := Finset.card_sdiff_add_card_eq_card sub
    rw [Finset.card_univ] at C
    rw [← Mdef]
    exact_mod_cast C
  have size : (1-γ)*M ≤ I.card := by nlinarith
  have half : M/2 ≤ (I.card : ℝ) := by nlinarith
  refine ⟨I,size,fun u => ?_⟩
  have P : ∑ i ∈ I, f u i ≤ t*S := by
    calc
      _ ≤ ∑ i ∈ I, t*(f u i/w i) := by
        apply Finset.sum_le_sum
        intro i hi
        have small := (Finset.mem_filter.mp hi).2
        by_cases Z : w i=0
        · simp [vanish u i Z]
        have W : 0 < w i := lt_of_le_of_ne (w0 i) (Ne.symm Z)
        rw [← mul_div_assoc, le_div_iff₀ W]
        exact mul_le_mul_of_nonneg_right small (f0 u i) |> fun e => by simpa [mul_comm] using e
      _ = t*(∑ i ∈ I, f u i/w i) := (Finset.mul_sum ..).symm
      _ ≤ t*S := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => div_nonneg (f0 u i) (w0 i))).trans
          (dual u)) tp.le
  have Ipos : 0 < (I.card : ℝ) := by linarith
  rw [inv_mul_eq_div, div_le_iff₀ Ipos]
  apply P.trans
  calc
    t*S = (2 * (S/M)^2 / γ)*(M/2) := by
      dsimp [t]; field_simp [Mpos.ne',γ0.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left half (by positivity)

end CondGeoVerif.Supplement

open Filter Set Finset
open scoped BigOperators Topology
namespace CondGeoVerif.Supplement

noncomputable def cgRobustMix {ι : Type*} (a b : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  (1-t)*a i+t*b i

theorem cg_robust_mix_lower {ι : Type*} (a b : ι → ℝ) (a0 : ∀ i, 0 ≤ a i)
    (b0 : ∀ i, 0 ≤ b i) (t : ℝ) (ht : t ∈ Set.Icc 0 1) (i : ι) :
    (1-t)*Real.sqrt (a i) ≤ Real.sqrt (cgRobustMix a b t i) := by
  have P : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  calc
    _ ≤ Real.sqrt (1-t)*Real.sqrt (a i) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have V := Real.sq_sqrt P
      have W : (1-t)^2 ≤ 1-t := by nlinarith [mul_nonneg ht.1 P]
      nlinarith [Real.sqrt_nonneg (1-t), sq_nonneg (Real.sqrt (1-t)-(1-t))]
    _ = Real.sqrt ((1-t)*a i) := (Real.sqrt_mul P _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by unfold cgRobustMix; nlinarith [mul_nonneg ht.1 (b0 i)])

theorem cg_robust_max_sqrt_support {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i)
    (H : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i,Real.sqrt (cgRobustMix a b t i)) ≤ ∑ i,Real.sqrt (a i)) :
    ∀ i, a i = 0 → b i = 0 := by
  classical
  intro i hi
  by_contra hb
  have bp : 0 < b i := lt_of_le_of_ne (b0 i) (Ne.symm hb)
  let S := ∑ j, Real.sqrt (a j)
  have S0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  let t := min (1/2:ℝ) (b i/(2*(S^2+1)))
  have tp : 0 < t := by unfold t; positivity
  have t1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have T : t ∈ Set.Icc (0:ℝ) 1 := ⟨tp.le,t1⟩
  have SMALL : t*S^2 < b i := by
    have B : t ≤ b i/(2*(S^2+1)) := min_le_right _ _
    have P := (le_div_iff₀ (by positivity : 0 < 2*(S^2+1))).mp B
    nlinarith [mul_nonneg tp.le (sq_nonneg S)]
  let A := (Finset.univ : Finset ι).erase i
  have S' : (∑ j ∈ A, Real.sqrt (a j))=S := by
    have E := Finset.sum_erase_add (Finset.univ : Finset ι)
      (fun j => Real.sqrt (a j)) (Finset.mem_univ i)
    simpa [hi,A,S] using E
  have G : Real.sqrt (t*b i) + (1-t)*S ≤ S := by
    calc
      _ = Real.sqrt (cgRobustMix a b t i) + ∑ j ∈ A, (1-t)*Real.sqrt (a j) := by
        rw [← Finset.mul_sum,S']
        simp [cgRobustMix,hi]
      _ ≤ Real.sqrt (cgRobustMix a b t i) + ∑ j ∈ A, Real.sqrt (cgRobustMix a b t j) :=
        add_le_add le_rfl (Finset.sum_le_sum (fun j _ => cg_robust_mix_lower a b a0 b0 t T j))
      _ = ∑ j,Real.sqrt (cgRobustMix a b t j) := by
        rw [add_comm]
        exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
      _ ≤ _ := H t T
  have R : Real.sqrt (t*b i) ≤ t*S := by linarith
  have sq := Real.sq_sqrt (mul_nonneg tp.le (b0 i))
  have X : (Real.sqrt (t*b i))^2 ≤ (t*S)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr R)
      (add_nonneg (mul_nonneg tp.le S0) (Real.sqrt_nonneg (t*b i)))]
  have Contra := mul_lt_mul_of_pos_left SMALL tp
  nlinarith

end CondGeoVerif.Supplement

open Filter Set Finset
open scoped BigOperators Topology
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1300000 in
/-- At the maximizer of the sum of square roots along a convex segment, a
single vector of square-root weights controls every feasible direction. -/
theorem cg_robust_max_sqrt_tangent {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i)
    (H : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i,Real.sqrt (cgRobustMix a b t i)) ≤ ∑ i,Real.sqrt (a i)) :
    (∑ i, b i / Real.sqrt (a i)) ≤ ∑ i,Real.sqrt (a i) := by
  classical
  have off := cg_robust_max_sqrt_support a b a0 b0 H
  let g (i : ι) (t : ℝ) :=
    if a i = 0 then 0 else
      (b i-a i)/(Real.sqrt (cgRobustMix a b t i)+Real.sqrt (a i))
  have gcont (i : ι) : ContinuousAt (g i) 0 := by
    by_cases Z : a i=0
    · simp only [g,if_pos Z]
      exact continuousAt_const
    · have h : Continuous (fun t => cgRobustMix a b t i) := by
        unfold cgRobustMix
        fun_prop
      rw [show g i = (fun t => (b i-a i)/(Real.sqrt (cgRobustMix a b t i)+Real.sqrt (a i))) by
        funext t; simp [g,Z]]
      apply ContinuousAt.div continuousAt_const (h.continuousAt.sqrt.add continuousAt_const)
      exact (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (a0 i) (Ne.symm Z)))).ne'
  have cont : ContinuousAt (fun t => ∑ i,g i t) 0 := by
    have Hsum (s : Finset ι) : ContinuousAt (fun t => ∑ i ∈ s,g i t) 0 := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y:=(0:ℝ)))
      | insert i s hi ih => simpa only [Finset.sum_insert hi,Pi.add_def] using (gcont i).add ih
    exact Hsum Finset.univ
  have cut (t : ℝ) (T : t ∈ Set.Ioo (0:ℝ) 1) : (∑ i,g i t) ≤ 0 := by
    have e (i : ι) : t*(g i t) =
        Real.sqrt (cgRobustMix a b t i) - Real.sqrt (a i) := by
      by_cases Z : a i=0
      · simp [g,Z,off i Z,cgRobustMix]
      · have AA := Real.sqrt_pos.mpr (lt_of_le_of_ne (a0 i) (Ne.symm Z))
        have mix0 : 0 ≤ cgRobustMix a b t i := by
          unfold cgRobustMix
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr T.2.le) (a0 i)) (mul_nonneg T.1.le (b0 i))
        have DD : Real.sqrt (cgRobustMix a b t i)+Real.sqrt (a i) ≠ 0 :=
          (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) AA).ne'
        simp only [g,if_neg Z, ← mul_div_assoc]
        apply (div_eq_iff DD).mpr
        have A := Real.sq_sqrt (a0 i)
        have B := Real.sq_sqrt mix0
        unfold cgRobustMix at B ⊢
        nlinarith
    have B : t*(∑ i,g i t) ≤ 0 := by
      rw [Finset.mul_sum]
      simp_rw [e,Finset.sum_sub_distrib]
      exact sub_nonpos.mpr (H t ⟨T.1.le,T.2.le⟩)
    exact nonpos_of_mul_nonpos_right B T.1
  haveI : NeBot (𝓝[Set.Ioo (0:ℝ) 1] 0) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    norm_num
  have L : (∑ i,g i 0) ≤ 0 := le_of_tendsto
    cont.continuousWithinAt (eventually_mem_nhdsWithin.mono cut)
  have identity (i : ι) : 2*g i 0 = b i / Real.sqrt (a i) - Real.sqrt (a i) := by
    by_cases Z : a i=0
    · simp [g,Z,off i Z]
    have R : 0 < Real.sqrt (a i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (a0 i) (Ne.symm Z))
    simp only [g, if_neg Z, cgRobustMix, sub_zero, one_mul,zero_mul,add_zero]
    have Q := Real.sq_sqrt (a0 i)
    field_simp [R.ne',show Real.sqrt (a i)+Real.sqrt (a i) ≠ 0 by positivity]
    nlinarith
  have S := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2 by norm_num) L
  rw [Finset.mul_sum] at S
  simp_rw [identity,Finset.sum_sub_distrib] at S
  exact sub_nonpos.mp S

end CondGeoVerif.Supplement

open Filter Set Finset
open scoped BigOperators Topology
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Turn a uniform square-root bound over mixtures into one common trimming
certificate. Works for infinite, compact families of directions. -/
theorem cg_robust_convex_trim {ι U : Type*} [Fintype ι] [TopologicalSpace U]
    (D : Set U) (DN : D.Nonempty) (DC : IsCompact D) (q : U → ι → ℝ)
    (qc : Continuous q) (q0 : ∀ u ∈ D, ∀ i, 0 ≤ q u i)
    (S : ℝ) (S0 : 0 ≤ S)
    (cap : ∀ a ∈ convexHull ℝ (q '' D), (∑ i,Real.sqrt (a i)) ≤ S)
    (M : ℝ) (Mp : 0 < M) (Md : (Fintype.card ι : ℝ) = M)
    (γ : ℝ) (γ0 : 0 < γ) (γ1 : γ < 1 / 2) :
    ∃ I : Finset ι, (1-γ)*M ≤ I.card ∧
      ∀ u ∈ D, (I.card : ℝ)⁻¹ * ∑ i ∈ I, q u i ≤ 2*(S/M)^2/γ := by
  classical
  let G := convexHull ℝ (q '' D)
  let K := closure G
  let A (a : ι → ℝ) := ∑ i,Real.sqrt (a i)
  have qcA : Continuous A := continuous_finsetSum _ (fun i _ => (continuous_apply i).sqrt)
  have Kcomp : IsCompact K := ((isBounded_convexHull).mpr
    (DC.image qc).isBounded).isCompact_closure
  have Knon : K.Nonempty := (DN.image q).mono
    ((subset_convexHull ℝ (q '' D)).trans subset_closure)
  have Kconv : Convex ℝ K := (convex_convexHull ℝ (q '' D)).closure
  have N : ∀ a ∈ K, ∀ i, 0 ≤ a i := by
    intro a ha i
    have H : G ⊆ {a | 0 ≤ a i} := by
      apply convexHull_min
      · rintro b ⟨u,hu,rfl⟩
        exact q0 u hu i
      · intro x hx y hy c d c0 d0 _
        exact add_nonneg (mul_nonneg c0 hx) (mul_nonneg d0 hy)
    exact (closure_minimal H (isClosed_le continuous_const (continuous_apply i))) ha
  have Qcap : ∀ a ∈ K, A a ≤ S := by
    intro a ha
    exact (closure_minimal cap (isClosed_le qcA continuous_const)) ha
  obtain ⟨a,ha,hm⟩ := Kcomp.exists_isMaxOn Knon qcA.continuousOn
  have segment (u : D) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∑ i,Real.sqrt (cgRobustMix a (q u) t i) ≤ ∑ i,Real.sqrt (a i) := by
    have Q : q u ∈ K := subset_closure (subset_convexHull ℝ _ ⟨u,u.property,rfl⟩)
    have R : (1-t) • a + t • q u ∈ K :=
      Kconv ha Q (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hm R
  let w i := Real.sqrt (a i)
  let f (u : D) i := q u i
  have vanish (u : D) (i : ι) (h : w i = 0) : f u i = 0 := by
    have h' : a i = 0 := by
      have Q := Real.sq_sqrt (N a ha i)
      change Real.sqrt (a i) = 0 at h
      rw [h] at Q
      simpa using Q.symm
    exact cg_robust_max_sqrt_support a (q u) (N a ha) (q0 u u.property) (segment u) i h'
  have dual (u : D) : (∑ i,f u i/w i) ≤ S :=
    (cg_robust_max_sqrt_tangent a (q u) (N a ha) (q0 u u.property) (segment u)).trans (Qcap a ha)
  obtain ⟨I,hi,upper⟩ := cg_robust_trim_weight_certificate w (fun i => Real.sqrt_nonneg _)
    f (fun u i => q0 u u.property i) vanish M Mp Md γ γ0 γ1 S S0 (Qcap a ha) dual
  exact ⟨I,hi,fun u hu => upper ⟨u,hu⟩⟩

end CondGeoVerif.Supplement

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustNormalAbs : ℝ := ∫ x : ℝ, |x| ∂gaussianReal 0 1

theorem cg_robust_normal_abs_pos : 0 < cgRobustNormalAbs := by
  let μ := gaussianReal 0 1
  have I : Integrable (fun x : ℝ => |x|) μ :=
    ((memLp_id_gaussianReal (μ:=0) (v:=1) 1).integrable (by simp)).abs
  have N : 0 ≤ cgRobustNormalAbs := integral_nonneg (fun _ => abs_nonneg _)
  apply lt_of_le_of_ne N
  intro H
  have E := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) I).mp H.symm
  have Z : (fun x : ℝ => x) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [E] with x hx
    exact abs_eq_zero.mp hx
  have V := variance_congr Z
  change Var[fun x : ℝ => x; gaussianReal 0 1] = _ at V
  rw [variance_fun_id_gaussianReal, show (fun _ : ℝ => (0:ℝ)) = 0 from rfl, variance_zero] at V
  norm_num at V

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem cg_robust_gauss_abs (L : StrongDual ℝ E) :
    (∫ x, |L x| ∂stdGaussian E) = cgRobustNormalAbs * ‖L‖ := by
  change (∫ x, (fun y : ℝ => |y|) (L x) ∂stdGaussian E) = _
  rw [← integral_map L.continuous.aemeasurable (by fun_prop),
    IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have E : (.mk (‖L‖^2) (sq_nonneg _) : ℝ≥0) = (‖L‖^2).toNNReal :=
    (Real.toNNReal_of_nonneg (sq_nonneg _)).symm
  have P := gaussianReal_map_const_mul (μ:=0) (v:=1) ‖L‖
  rw [mul_zero,mul_one,E] at P
  rw [← P, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (norm_nonneg L)]
  rw [integral_const_mul, mul_comm]
  rfl

theorem cg_robust_gauss_square_integrable (L : StrongDual ℝ E) :
    Integrable (fun x => (L x)^2) (stdGaussian E) := by
  have I := IsGaussian.memLp_dual (stdGaussian E) L 2 (by norm_num)
  simpa only [Real.norm_eq_abs, sq_abs] using I.integrable_norm_pow (p:=2) (by norm_num)

theorem cg_robust_gauss_square (L : StrongDual ℝ E) :
    (∫ x, (L x)^2 ∂stdGaussian E) = ‖L‖^2 := by
  have H := variance_eq_integral (μ:=stdGaussian E) L.continuous.aemeasurable
  simpa only [integral_strongDual_stdGaussian,sub_zero, variance_dual_stdGaussian] using H.symm

end CondGeoVerif.Supplement

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustLinear {J : Type*} [Fintype J] (a : J → ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ J) := innerSL ℝ (WithLp.toLp 2 a)

theorem cg_robust_linear_apply {J : Type*} [Fintype J] (a : J → ℝ)
    (x : EuclideanSpace ℝ J) : cgRobustLinear a x = ∑ j, a j*x j := by
  simp [cgRobustLinear,innerSL_apply_apply,PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem cg_robust_linear_sq {J : Type*} [Fintype J] (a : J → ℝ) :
    ‖cgRobustLinear a‖^2 = ∑ j, (a j)^2 := by
  rw [cgRobustLinear,innerSL_apply_norm,EuclideanSpace.real_norm_sq_eq]

noncomputable def cgRobustProbe {J K : Type*} [Fintype J] [Fintype K]
    (w : J → ℝ) (u : J → EuclideanSpace ℝ K) (z : EuclideanSpace ℝ J) : EuclideanSpace ℝ K :=
  ∑ j, (Real.sqrt (w j) * z j) • u j

theorem cg_robust_probe_inner {J K : Type*} [Fintype J] [Fintype K]
    (w : J → ℝ) (u : J → EuclideanSpace ℝ K) (z : EuclideanSpace ℝ J) (v : EuclideanSpace ℝ K) :
    ⟪cgRobustProbe w u z, v⟫ = cgRobustLinear (fun j => Real.sqrt (w j) * ⟪u j,v⟫) z := by
  rw [cgRobustProbe,cg_robust_linear_apply,sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left]
  ring

theorem cg_robust_probe_coord {J K : Type*} [Fintype J] [Fintype K]
    (w : J → ℝ) (u : J → EuclideanSpace ℝ K) (z : EuclideanSpace ℝ J) (i : K) :
    cgRobustProbe w u z i = cgRobustLinear (fun j => Real.sqrt (w j) * u j i) z := by
  rw [cgRobustProbe,cg_robust_linear_apply]
  change (EuclideanSpace.proj i) (∑ j, (Real.sqrt (w j) * z j) • u j) = _
  rw [map_sum]
  simp only [map_smul,EuclideanSpace.coe_proj,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cg_robust_probe_expected_norm {J K : Type*} [Fintype J] [Fintype K]
    (w : J → ℝ) (u : J → EuclideanSpace ℝ K) (w0 : ∀ j, 0 ≤ w j)
    (ws : ∑ j,w j=1) (u1 : ∀ j, ‖u j‖ ≤ 1) :
    let μ := stdGaussian (EuclideanSpace ℝ J)
    Integrable (fun z => ‖cgRobustProbe w u z‖) μ ∧ (∫ z, ‖cgRobustProbe w u z‖ ∂μ) ≤ 1 := by
  classical
  intro μ
  let L (i : K) := cgRobustLinear (fun j => Real.sqrt (w j)*u j i)
  have coordinates (x : EuclideanSpace ℝ J) :
      ‖cgRobustProbe w u x‖^2 = ∑ i,L i x ^2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq,cg_robust_probe_coord,L]
  have sqint : Integrable (fun z => ‖cgRobustProbe w u z‖^2) μ := by
    simp_rw [coordinates]
    exact integrable_finsetSum _ (fun i _ => cg_robust_gauss_square_integrable (L i))
  have normint : Integrable (fun z => ‖cgRobustProbe w u z‖) μ := by
    refine ((integrable_const (1:ℝ)).add sqint).mono' (by unfold cgRobustProbe; fun_prop) ?_
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      change ‖cgRobustProbe w u z‖ ≤ 1 + ‖cgRobustProbe w u z‖^2
      nlinarith [sq_nonneg (‖cgRobustProbe w u z‖ - 1)])
  have sqbd : (∫ z, ‖cgRobustProbe w u z‖^2 ∂μ) ≤ 1 := by
    simp_rw [coordinates]
    rw [integral_finsetSum _ (fun i _ => cg_robust_gauss_square_integrable (L i))]
    change (∑ i,∫ z,L i z^2 ∂stdGaussian (EuclideanSpace ℝ J)) ≤ (1:ℝ)
    simp_rw [cg_robust_gauss_square,L,cg_robust_linear_sq,mul_pow,Real.sq_sqrt (w0 _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    rw [← ws]
    apply Finset.sum_le_sum
    intro j _
    have P : ‖u j‖^2 ≤ 1 := by nlinarith [norm_nonneg (u j),u1 j]
    simpa using mul_le_mul_of_nonneg_left P (w0 j)
  refine ⟨normint,?_⟩
  have P : (∫ z, ‖cgRobustProbe w u z‖ ∂μ) ≤
      ∫ z, (1+‖cgRobustProbe w u z‖^2)/2 ∂μ := by
    apply integral_mono normint (((integrable_const (1:ℝ)).add sqint).div_const 2)
    intro z
    change ‖cgRobustProbe w u z‖ ≤ (1+‖cgRobustProbe w u z‖^2)/2
    nlinarith [sq_nonneg (‖cgRobustProbe w u z‖-1)]
  rw [integral_div,integral_add (integrable_const _) sqint] at P
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at P
  linarith

end CondGeoVerif.Supplement

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustQuadratics {I K : Type*} [Fintype K]
    (v : I → EuclideanSpace ℝ K) (u : EuclideanSpace ℝ K) (i : I) := ⟪u,v i⟫^2

set_option maxHeartbeats 1500000 in
/-- Gaussian factorization for the square-root functional on mixtures of
directional squared projections. The bound is dimension independent. -/
theorem cg_robust_sqrt_majorant {I K : Type*} [Fintype I] [Fintype K]
    (v : I → EuclideanSpace ℝ K) (R : ℝ) (R0 : 0 ≤ R)
    (bound : ∀ x : EuclideanSpace ℝ K, (∑ i,|⟪x,v i⟫|) ≤ R*‖x‖)
    (a : I → ℝ)
    (M : a ∈ convexHull ℝ (cgRobustQuadratics v '' Metric.closedBall 0 1)) :
    (∑ i,Real.sqrt (a i)) ≤ R / cgRobustNormalAbs := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at M
  obtain ⟨J,_,w,z,w0,ws,H,eq⟩ := M
  choose u uB U using H
  have U1 (j : J) : ‖u j‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using uB j
  let μ := stdGaussian (EuclideanSpace ℝ J)
  let Y := cgRobustProbe w u
  let L (i : I) := cgRobustLinear (fun j => Real.sqrt (w j) * ⟪u j,v i⟫)
  have Aq (i : I) : a i = ∑ j,w j*⟪u j,v i⟫^2 := by
    have Q := congrFun eq i
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← U,cgRobustQuadratics] using Q.symm
  have Ln (i : I) : ‖L i‖ = Real.sqrt (a i) := by
    symm
    have a0 : 0 ≤ a i := by
      rw [Aq]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (w0 j) (sq_nonneg _))
    apply (Real.sqrt_eq_iff_eq_sq a0 (norm_nonneg (L i))).2
    rw [Aq]
    simp only [L,cg_robust_linear_sq]
    simp_rw [mul_pow,Real.sq_sqrt (w0 _)]
  have form (i : I) (x : EuclideanSpace ℝ J) : ⟪Y x,v i⟫ = L i x :=
    cg_robust_probe_inner w u x (v i)
  have Iabs (i : I) : Integrable (fun x => |⟪Y x,v i⟫|) μ := by
    simp_rw [form]
    exact (IsGaussian.integrable_dual μ (L i)).abs
  have I (i : I) : (∫ x, |⟪Y x,v i⟫| ∂μ) = cgRobustNormalAbs*Real.sqrt (a i) := by
    simp_rw [form]
    exact (cg_robust_gauss_abs (L i)).trans (congrArg (fun r => cgRobustNormalAbs*r) (Ln i))
  have F := cg_robust_probe_expected_norm w u w0 ws U1
  have E : (∫ x, ∑ i,|⟪Y x,v i⟫| ∂μ) ≤ ∫ x, R*‖Y x‖ ∂μ :=
    integral_mono (integrable_finsetSum _ (fun i _ => Iabs i))
      (F.1.const_mul R) (fun x => bound (Y x))
  rw [integral_finsetSum _ (fun i _ => Iabs i),integral_const_mul] at E
  simp_rw [I,← Finset.mul_sum] at E
  apply (le_div_iff₀ cg_robust_normal_abs_pos).mpr
  rw [mul_comm]
  exact E.trans ((mul_le_mul_of_nonneg_left F.2 R0).trans_eq (mul_one R))

end CondGeoVerif.Supplement

open Filter Set Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Lemma 4.9 of Aliakbarpour, Liu and Yin, after splitting out the reusable
Gaussian majorant and convex trimming arguments. The proof does not depend
on the dimension or on knowing a particular robust mean estimator. -/
theorem cg_robust_doublecorr_49 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N d : ℕ), 1 ≤ N → ∀ (v : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ),
        (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          ((N : ℝ))⁻¹ * ∑ i, |inner ℝ u (v i)| ≤ ρ) →
        ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
          ∃ I : Finset (Fin N), (1 - γ) * (N : ℝ) ≤ I.card ∧
            ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
              ((I.card : ℝ))⁻¹ * ∑ i ∈ I, |inner ℝ u (v i)| ^ 2 ≤ C * (ρ ^ 2 / γ) := by
  classical
  let c := cgRobustNormalAbs
  have cp : 0 < c := cg_robust_normal_abs_pos
  refine ⟨2*(1/c)^2,by positivity,?_⟩
  intro N d Np v ρ given γ gp gh
  have P : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  by_cases unit : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1
  swap
  · push Not at unit
    exact ⟨Finset.univ,by simp [Fintype.card_fin]; nlinarith, fun u hu => (unit u hu).elim⟩
  obtain ⟨u0,h0⟩ := unit
  have R0 : 0 ≤ ρ := le_trans (by positivity) (given u0 h0)
  have bound (x : EuclideanSpace ℝ (Fin d)) : (∑ i,|inner ℝ x (v i)|) ≤
      ((N:ℝ)*ρ)*‖x‖ := by
    by_cases Z : x=0
    · simp [Z]
    let y := ‖x‖⁻¹ • x
    have Xp : 0 < ‖x‖ := norm_pos_iff.mpr Z
    have y1 : ‖y‖ = 1 := by
      rw [show y = ‖x‖⁻¹ • x from rfl, norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr Xp.le),inv_mul_cancel₀ Xp.ne']
    have A := given y y1
    have e : (∑ i, |inner ℝ y (v i)|) = ‖x‖⁻¹*(∑ i,|inner ℝ x (v i)|) := by
      simp_rw [y,real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr Xp.le), ← Finset.mul_sum]
    rw [e,← mul_assoc,← mul_inv] at A
    rw [← div_eq_inv_mul] at A
    have Q := (div_le_iff₀ (mul_pos P Xp)).mp A
    simpa [mul_assoc,mul_left_comm,mul_comm] using Q
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  let S := (N:ℝ)*ρ/c
  have DC : IsCompact D := isCompact_closedBall _ _
  have DN : D.Nonempty := ⟨0,by simp [D]⟩
  have cont : Continuous (cgRobustQuadratics v) := by
    apply continuous_pi
    intro i
    unfold cgRobustQuadratics
    fun_prop
  have cap (a : Fin N → ℝ) (ha : a ∈ convexHull ℝ (cgRobustQuadratics v '' D)) :
      (∑ i,Real.sqrt (a i)) ≤ S := cg_robust_sqrt_majorant v _ (by positivity) bound a ha
  obtain ⟨I,hi,hI⟩ := cg_robust_convex_trim D DN DC _ cont
    (fun u _ i => sq_nonneg _) S (by dsimp [S]; positivity) cap N P
    (by simp [Fintype.card_fin]) γ gp gh
  refine ⟨I,hi,fun u hu => ?_⟩
  have hD : u ∈ D := by simp [D,Metric.mem_closedBall,dist_zero_right,hu]
  have A := hI u hD
  have E : 2*(S/N)^2/γ = (2*(1/c)^2)*(ρ^2/γ) := by
    dsimp [S]; field_simp [P.ne',cp.ne',gp.ne'] <;> ring
  simpa only [cgRobustQuadratics,sq_abs,E] using A

end CondGeoVerif.Supplement

open DoubleCorrRME

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N d : ℕ), 1 ≤ N → ∀ (v : Fin N → Vec d) (ρ : ℝ),
        (∀ u : Vec d, ‖u‖ = 1 → ((N : ℝ))⁻¹ * ∑ i, |inner ℝ u (v i)| ≤ ρ) →
        ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
          ∃ I : Finset (Fin N), (1 - γ) * (N : ℝ) ≤ I.card ∧
            ∀ u : Vec d, ‖u‖ = 1 →
              ((I.card : ℝ))⁻¹ * ∑ i ∈ I, |inner ℝ u (v i)| ^ 2 ≤ C * (ρ ^ 2 / γ) := by
  exact CondGeoVerif.Supplement.cg_robust_doublecorr_49

#print axioms solution
