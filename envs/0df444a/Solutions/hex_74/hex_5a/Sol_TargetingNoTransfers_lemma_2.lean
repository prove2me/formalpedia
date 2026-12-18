-- Prove2me | solution 1 for TargetingNoTransfers.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:07:17.222717+00:00
-- url     : https://prove2.me/submissions/aa4fd6f5-e922-4dba-92fd-94abf6fe931e

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace
import Theorems.hex_d6.hex_a7.Thm_TargetingNoTransfers_green_cost_identity
import Theorems.hex_4f.hex_89.Thm_TargetingNoTransfers_region_cost_identity
import Theorems.hex_32.hex_3e.Thm_TargetingNoTransfers_fact_4

section
open MeasureTheory Set Function
open ContinuousLinearMap hiding mk
open Filter hiding mk
open scoped Topology Convolution ContDiff
private theorem convolution_approximation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : NNReal} (u : E → ℝ) (hu : LipschitzWith K u) :
    ∃ f : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧ (∀ n, LipschitzWith K (f n)) ∧
      (∀ n x, dist (f n x) (u x) ≤ K) ∧ (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ u x))) := by
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ha (n) : 0 < a n := by dsimp [a]; positivity
  let φ (n : ℕ) : ContDiffBump (0 : E) := ⟨a n/2,a n,half_pos (ha _),half_lt_self (ha _)⟩
  let k (n : ℕ) := (φ n).normed μ
  let f (n : ℕ) := k n ⋆[lsmul ℝ ℝ,μ] u
  let D := fderiv ℝ u
  have lim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi (n : ℕ) := (φ n).integrable_normed (μ := μ)
  have hc (n : ℕ) : ContDiff ℝ ∞ (f n) := (φ n).hasCompactSupport_normed.contDiff_convolution_left _
    (φ n).contDiff_normed hu.continuous.locallyIntegrable
  have hdn (x : E) : ‖D x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hu
  have hdm : Measurable D := measurable_fderiv ℝ u
  have hloc : LocallyIntegrable D μ := by
    apply locallyIntegrable_iff.mpr
    intro A hA
    letI : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hA.measure_lt_top (μ := μ)⟩
    exact Integrable.of_bound hdm.aestronglyMeasurable K (ae_of_all _ hdn)
  have hDer (n : ℕ) (x : E) : fderiv ℝ (f n) x = (k n ⋆[lsmul ℝ ℝ,μ] D) x := by
    let F (z y : E) := k n y * u (z-y)
    have hkc : Continuous (k n) := (φ n).continuous_normed
    have hs : HasCompactSupport (k n) := (φ n).hasCompactSupport_normed
    have hF' : AEStronglyMeasurable (fun y => k n y • D (x-y)) μ :=
      (hkc.measurable.smul (hdm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    have hdiff : ∀ᵐ y ∂μ, DifferentiableAt ℝ u (x-y) :=
      (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae (hu.ae_differentiableAt (μ := μ))
    apply HasFDerivAt.fderiv
    apply (hasFDerivAt_integral_of_dominated_loc_of_lip' (F := F) (s := univ)
      (bound := fun y => k n y * K) (F' := fun y => k n y • D (x-y)) univ_mem
      (fun z _ => (hkc.mul (hu.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      ((hkc.mul (hu.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hs.mul_right)
      hF' _ ((hi n).mul_const _) _).2
    · filter_upwards with y z _
      dsimp [F]
      rw [← mul_sub,abs_mul,abs_of_nonneg ((φ n).nonneg_normed _)]
      have h := hu.norm_sub_le (z-y) (x-y)
      rw [sub_sub_sub_cancel_right] at h
      calc k n y * ‖u (z-y)-u (x-y)‖ ≤ k n y*(K*‖z-x‖) := mul_le_mul_of_nonneg_left h ((φ n).nonneg_normed y)
        _ = _ := by ring
    · filter_upwards [hdiff] with y hy
      have h : HasFDerivAt (fun z : E => u (z-y)) (D (x-y)) x := by
        simpa [D,Function.comp_def] using hy.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
      exact h.const_mul (k n y)
  have bound (n : ℕ) (x : E) : ‖fderiv ℝ (f n) x‖ ≤ K := by
    rw [hDer]
    change ‖∫ y, k n y • D (x-y) ∂μ‖ ≤ K
    calc _ ≤ ∫ y, k n y * K ∂μ := by
                apply norm_integral_le_of_norm_le ((hi n).mul_const _)
                filter_upwards with y
                rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ((φ n).nonneg_normed _)]
                exact mul_le_mul_of_nonneg_left (hdn _) ((φ n).nonneg_normed _)
      _ = _ := by rw [integral_mul_const]; simp [k,(φ n).integral_normed]
  refine ⟨f,hc,fun n => lipschitzWith_of_nnnorm_fderiv_le ((hc n).differentiable (by simp)) (fun x => ?_),
    ?_, fun x => ContDiffBump.convolution_tendsto_right_of_continuous lim hu.continuous x,?_⟩
  · exact_mod_cast bound n x
  · intro n x
    apply (φ n).dist_normed_convolution_le hu.continuous.aestronglyMeasurable
    intro y hy
    have ht : dist y x ≤ 1 := (show dist y x < a n from hy).le.trans (by
      dsimp [a]; apply (div_le_iff₀ (by positivity)).2; simp)
    exact (hu.dist_le_mul y x).trans (by simpa using mul_le_mul_of_nonneg_left ht K.coe_nonneg)
  · simp_rw [hDer]
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable lim
      (K := 2) (Eventually.of_forall fun n => by dsimp [φ]; linarith) hloc

open TargetingNoTransfers
private lemma vertex {N} (i : Fin N) : basisVec i ∈ simplex N := by
  constructor
  · intro j; simp [basisVec,mk]; split <;> norm_num
  · simp [basisVec,mk]

private lemma prod_inner {N} (x y : Pt N) : dot x y = inner ℝ x y := by
  simp [dot,PiLp.inner_apply,Real.inner_apply,mul_comm]

private abbrev T (N : ℕ) := tangentSubspace N
private def aff {N} [NeZero N] (t : T N) : Pt N := basisVec (0 : Fin N)+(t : Pt N)

private lemma chart_isometry {N} [NeZero N] : Isometry (aff (N := N)) :=
  (isometry_add_left (basisVec (0 : Fin N))).comp isometry_subtype_coe

private lemma chart_dim {N} [NeZero N] : Module.finrank ℝ (T N) = N-1 := by
  let f : Pt N →ₗ[ℝ] ℝ := {
    toFun := fun v => ∑ i, v i
    map_add' := by simp [Finset.sum_add_distrib]
    map_smul' := by simp [Finset.mul_sum] }
  have hn : f ≠ 0 := by
    intro h
    have hh := DFunLike.congr_fun h (basisVec (0:Fin N))
    change ∑ i, basisVec (0:Fin N) i = 0 at hh
    rw [(vertex 0).2] at hh; norm_num at hh
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  change Module.finrank ℝ (T N) + 1 = Module.finrank ℝ (Pt N) at hd
  simp at hd
  omega

private lemma chart_ae {N} [NeZero N] (p : Pt N → Prop)
    (h : ∀ᵐ t ∂(μH[(Module.finrank ℝ (T N) : ℝ)] : Measure (T N)), aff t ∈ simplex N → p (aff t)) :
    ∀ᵐ θ ∂((volH N).restrict (simplex N)), p θ := by
  let d := Module.finrank ℝ (T N)
  have hs : MeasurableSet (simplex N) := by
    have e : simplex N = mk '' stdSimplex ℝ (Fin N) := by
      ext θ
      exact ⟨fun h => ⟨θ.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
    rw [e]
    exact ((isCompact_stdSimplex ℝ (Fin N)).image (PiLp.continuous_toLp 2 _)).measurableSet
  have hsub : simplex N ⊆ range (aff (N := N)) := by
    intro θ ht
    let b := basisVec (0:Fin N)
    refine ⟨⟨θ-b,?_⟩,by simp [aff,b]⟩
    change ∑ i, (θ i - b i) = 0
    simp [Finset.sum_sub_distrib,ht.2,b,(vertex 0).2]
  have hm := chart_isometry (N := N)
  have ha : ∀ᵐ θ ∂Measure.map aff (μH[(d:ℝ)] : Measure (T N)), θ ∈ simplex N → p θ :=
    hm.isClosedEmbedding.measurableEmbedding.ae_map_iff.mpr h
  rw [hm.map_hausdorffMeasure (.inl (by positivity))] at ha
  have hb := (ae_restrict_iff' hs).mpr ha
  rw [Measure.restrict_restrict_of_subset hsub] at hb
  unfold volH hausdorffNorm
  rw [← chart_dim (N := N), Measure.restrict_smul]
  exact Measure.ae_smul_measure hb _


theorem TargetingGreen.chart_smoothing {N} [NeZero N] {U : Pt N → ℝ} {K : NNReal} (hu : LipschitzOnWith K U (simplex N)) :
    ∃ F : ℕ → Pt N → ℝ, (∀ n, ContDiff ℝ ∞ (F n)) ∧
      (∀ n θ, θ ∈ simplex N → dist (F n θ) (U θ) ≤ K) ∧
      (∀ θ ∈ simplex N, Tendsto (fun n => F n θ) atTop (𝓝 (U θ))) ∧
      (∀ n θ v, v ∈ tangentSpace N → ‖fderiv ℝ (F n) θ v‖ ≤ K*‖v‖) ∧
      (∀ᵐ θ ∂(volH N).restrict (simplex N), ∀ v ∈ tangentSpace N,
        Tendsto (fun n => fderiv ℝ (F n) θ v) atTop (𝓝 (dot (gradH U θ) v))) := by
  obtain ⟨g,hl,he⟩ := hu.extend_real
  let S : Set (T N) := aff ⁻¹' simplex N
  have hconv : Convex ℝ S := by
    intro t ht z hz a b ha hb hab
    have h (i : Fin N) : aff (a • t+b • z) i = a*aff t i+b*aff z i := by
      change basisVec 0 i + (a*(t:Pt N) i + b*(z:Pt N) i) = a*(basisVec 0 i+(t:Pt N) i)+b*(basisVec 0 i+(z:Pt N) i)
      linear_combination -(basisVec (0 : Fin N) i)*hab
    exact ⟨fun i => by rw [h]; exact add_nonneg (mul_nonneg ha (ht.1 i)) (mul_nonneg hb (hz.1 i)),
      by simp_rw [h]; rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ht.2,hz.2]; simpa⟩
  let ν : Measure (T N) := μH[(Module.finrank ℝ (T N) : ℝ)]
  have hz : ∀ᵐ t ∂ν, t ∉ frontier S := measure_eq_zero_iff_ae_notMem.mp (hconv.addHaar_frontier ν)
  let L := (tangentSubspace N).orthogonalProjectionOnto
  let back (x : Pt N) := L (x-basisVec (0:Fin N))
  have inv (t : T N) : back (aff t) = t := by simp [back,aff,L]
  have rightinv (θ : Pt N) (ht : θ ∈ simplex N) : aff (back θ) = θ := by
    let t : T N := ⟨θ-basisVec 0,by
      change ∑ i, (θ i-basisVec 0 i) = 0
      simp [Finset.sum_sub_distrib,ht.2,(vertex 0).2]⟩
    have h : θ = aff t := by simp [aff,t]
    rw [h,inv]
  have hback (θ : Pt N) : HasFDerivAt back L θ := by
    simpa [back,Function.comp_def] using L.hasFDerivAt.comp θ ((hasFDerivAt_id θ).sub_const (basisVec 0))
  obtain ⟨f,hf,hfl,hdist,hconvf,hconvD⟩ := convolution_approximation ν (g ∘ aff) (hl.comp chart_isometry.lipschitz)
  let F (n : ℕ) := f n ∘ back
  have smooth (n : ℕ) : ContDiff ℝ ∞ (F n) := (hf n).comp (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have deriv (n : ℕ) (θ : Pt N) : fderiv ℝ (F n) θ = (fderiv ℝ (f n) (back θ)).comp L :=
    (((hf n).differentiable (by simp) _).hasFDerivAt.comp θ (hback θ)).fderiv
  refine ⟨F,smooth,fun n θ ht => ?_,fun θ ht => ?_,fun n θ v hv => ?_,?_⟩
  · simpa [F,Function.comp_def,rightinv θ ht,he ht] using hdist n (back θ)
  · simpa [F,Function.comp_def,rightinv θ ht,he ht] using hconvf (back θ)
  · let v' : T N := ⟨v,hv⟩
    have heq : L v = v' := (tangentSubspace N).orthogonalProjectionOnto_mem_subspace_eq_self v'
    rw [deriv,ContinuousLinearMap.comp_apply,heq]
    exact ((fderiv ℝ (f n) (back θ)).le_opNorm v').trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitz ℝ (by simpa using hfl n)) (norm_nonneg v'))
  apply chart_ae
  filter_upwards [hz,hconvD,(hl.comp chart_isometry.lipschitz).ae_differentiableAt (μ := ν)] with t ht hconv_at hd ht'
  have hint : t ∈ interior S := by by_contra hn; exact ht ⟨subset_closure ht',hn⟩
  have evt (v : T N) : ∀ᶠ a : ℝ in 𝓝 0, t+a • v ∈ S := by
    have hc : ContinuousAt (fun a : ℝ => t+a • v) 0 := by fun_prop
    exact hc.eventually (by simpa using mem_interior_iff_mem_nhds.mp hint)
  have affline (v : T N) (a : ℝ) : aff (t+a • v) = aff t+a • (v : Pt N) := by
    simp [aff,add_assoc]

  let D := fderiv ℝ (g ∘ aff) t
  have line (v : T N) : HasDerivAt (fun a : ℝ => U (aff t+a • (v:Pt N))) (D v) 0 := by
    have hD : HasDerivAt (fun a : ℝ => t+a • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add t
    have hd' : HasFDerivAt (g ∘ aff) D (t+ (0:ℝ) • v) := by simpa [D] using hd.hasFDerivAt
    apply (hd'.comp_hasDerivAt 0 hD).congr_of_eventuallyEq
    filter_upwards [evt v] with a ha
    change U (aff t+a • (v:Pt N)) = g (aff (t+a • v))
    rw [← affline v]; exact he ha
  have hg : ∃ w, IsIntrinsicGrad U (aff t) w := by
    let w := (InnerProductSpace.toDual ℝ (T N)).symm D
    refine ⟨w,w.property,fun v hv => ?_⟩
    let v' : T N := ⟨v,hv⟩
    have eqn : dot (w : Pt N) v = D v' := by
      rw [prod_inner]; exact InnerProductSpace.toDual_symm_apply (x := v') (y := D)
    rw [eqn]; exact line v'
  have hgrad : IsIntrinsicGrad U (aff t) (gradH U (aff t)) := by
    unfold gradH; rw [dif_pos hg]; exact hg.choose_spec
  intro v hv
  let v' : T N := ⟨v,hv⟩
  have heq : L v = v' := (tangentSubspace N).orthogonalProjectionOnto_mem_subspace_eq_self v'
  simp_rw [deriv,ContinuousLinearMap.comp_apply,heq,inv]
  rw [(hgrad.2 v hv).unique (line v')]
  exact ((ContinuousLinearMap.apply ℝ ℝ v').continuous.tendsto _).comp hconv_at
end

section
open TargetingNoTransfers MeasureTheory Set
open Filter hiding mk
open scoped Topology ContDiff
namespace TargetingGreen
noncomputable section

lemma proj_tan {N} [NeZero N] (v : Pt N) : projTH v ∈ tangentSpace N := by
  change ∑ i, (v i-(∑ j, v j)/(N:ℝ)*1) = 0
  simp [Finset.sum_sub_distrib]; field_simp; simp [NeZero.ne (N:ℝ)]

lemma proj_id {N} (v : Pt N) (hv : v ∈ tangentSpace N) : projTH v = v := by
  simp [projTH,show ∑ i, v i = 0 from hv]

def projL (N : ℕ) : Pt N →L[ℝ] Pt N :=
  ContinuousLinearMap.id ℝ _ - ((∑ i : Fin N, EuclideanSpace.proj i) : Pt N →L[ℝ] ℝ).smulRight ((N:ℝ)⁻¹ • ones N)

lemma projL_apply {N} (z : Pt N) : projL N z = projTH z := by
  simp [projL,projTH,div_eq_mul_inv,smul_smul]

lemma tangent_decompose {N} (v : Pt N) (hv : v ∈ tangentSpace N) :
    ∑ j, v j • projTH (basisVec j) = v := by
  have h (j : Fin N) : ∑ i, basisVec j i = 1 := by simp [basisVec,mk]
  simp_rw [projTH,h,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,show ∑ j, v j = 0 from hv,zero_smul,sub_zero]
  ext i; simp [basisVec,mk,mul_ite]

lemma div_smul {N} (u : Pt N → ℝ) (X : Pt N → Pt N) (x : Pt N) (hu : DifferentiableAt ℝ u x)
    (hX : DifferentiableAt ℝ X x) (ht : X x ∈ tangentSpace N) :
    divH (fun θ => u θ • X θ) x = u x * divH X x + fderiv ℝ u x (X x) := by
  have der := (hu.hasFDerivAt.smul hX.hasFDerivAt).fderiv
  unfold divH
  change ∑ i, ((fderiv ℝ (u • X) x) (projTH (basisVec i))) i = _
  rw [der,Finset.mul_sum]
  conv_rhs => rhs; rw [← tangent_decompose (X x) ht,map_sum]
  simp [Finset.sum_add_distrib,mul_comm]

def W {N} (c : Pt N) (x : Pt N) := c - (∑ j, c j) • x
def Wt {N} (c : Pt N) (x : Pt N) := projL N (W c x)
lemma W_tan {N} (c θ : Pt N) (ht : θ ∈ hyperplane N) : W c θ ∈ tangentSpace N := by
  change ∑ i, (c i-(∑ j, c j)*θ i) = 0
  simp [Finset.sum_sub_distrib,← Finset.mul_sum,show ∑ i, θ i = 1 from ht]

lemma Wt_eq {N} (c θ : Pt N) (ht : θ ∈ hyperplane N) : Wt c θ = W c θ :=
  (projL_apply _).trans (proj_id _ (W_tan _ _ ht))

lemma smoothW {N} (c : Pt N) : ContDiff ℝ ∞ (W c) := by unfold W; fun_prop
lemma smoothWt {N} (c : Pt N) : ContDiff ℝ ∞ (Wt c) := (projL N).contDiff.comp (smoothW c)

lemma derW {N} (c θ v : Pt N) : fderiv ℝ (W c) θ v = -(∑ i,c i) • v := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) θ).const_smul (∑ i,c i)).const_sub c
  change fderiv ℝ (fun x : Pt N => c-(∑ j,c j) • id x) θ v = _
  have h : HasFDerivAt (W c) _ θ := hd
  change fderiv ℝ (W c) θ v = _
  rw [h.fderiv]; simp

lemma divWt {N} [NeZero N] (c θ : Pt N) : divH (Wt c) θ = divH (W c) θ := by
  unfold divH
  apply Finset.sum_congr rfl; intro i _
  change (fderiv ℝ (projL N ∘ W c) θ _) i = _
  rw [fderiv_comp θ (projL N).differentiableAt ((smoothW c).differentiable (by simp) _),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,projL_apply,derW,proj_id]
  exact (tangentSubspace N).smul_mem _ (proj_tan (basisVec i))

lemma cont_divW {N} (c : Pt N) : Continuous (divH (W c)) := by
  unfold divH; simp_rw [derW]; fun_prop

lemma green_smooth {N} [NeZero N] {ι : Type} [Fintype ι] {a : ι → Pt N}
    {g : Pt N → ℝ} {dg : Pt N → Pt N} {tr : Pt N → ℝ}
    (hg : GreenOn g dg tr a) (c : Pt N) (u : Pt N → ℝ) (hu : ContDiff ℝ ∞ u) :
    ∫ θ in polyRegion a, (u θ * (dot (dg θ) (W c θ) + g θ * divH (W c) θ) +
        g θ * fderiv ℝ u θ (W c θ)) ∂volH N =
      ∑ j, ∫ θ in polyRegion a ∩ {θ | dot (a j) θ = 0},
        u θ * tr θ * dot (W c θ) (conormalOf (a j)) ∂surf N := by
  let X (θ : Pt N) := u θ • Wt c θ
  have h := hg.2 X (hu.smul (smoothWt c)) (fun θ => by
    apply (tangentSubspace N).smul_mem
    rw [Wt,projL_apply]; exact proj_tan _)
  have hr : MeasurableSet (polyRegion a) := by
    have hh : MeasurableSet (hyperplane N) :=
      (isClosed_eq (by fun_prop : Continuous (fun x : Pt N => ∑ i, x i)) continuous_const).measurableSet
    have e : polyRegion a = hyperplane N ∩ ⋂ j, {θ | 0 ≤ dot (a j) θ} := by ext; simp [polyRegion]
    rw [e]; exact hh.inter (MeasurableSet.iInter fun j => (isClosed_le continuous_const (by unfold dot; fun_prop)).measurableSet)
  have hc (θ : Pt N) (ht : θ ∈ polyRegion a) : divH X θ = u θ * divH (W c) θ + fderiv ℝ u θ (W c θ) := by
    dsimp only [X]
    rw [div_smul _ _ _ ((hu.differentiable (by simp)) _) (((smoothWt c).differentiable (by simp)) _)
      (by rw [Wt,projL_apply]; exact proj_tan _),divWt,Wt_eq _ _ ht.1]
  calc _ = ∫ θ in polyRegion a, (dot (dg θ) (X θ) + g θ * divH X θ) ∂volH N := by
              apply setIntegral_congr_fun hr
              intro θ ht; dsimp only; rw [hc _ ht]
              have e : dot (dg θ) (X θ) = u θ * dot (dg θ) (W c θ) := by
                simp [X,Wt_eq _ _ ht.1,dot,Finset.mul_sum,mul_left_comm]
              rw [e]; ring
       _ = _ := h.trans (Finset.sum_congr rfl fun j _ => by
               have hm : MeasurableSet {θ | dot (a j) θ = 0} := (isClosed_eq (by unfold dot; fun_prop : Continuous (dot (a j))) continuous_const).measurableSet
               apply setIntegral_congr_fun (hr.inter hm)
               intro θ ht; simp [X,Wt_eq _ _ ht.1.1,dot,Finset.mul_sum,mul_assoc,mul_left_comm])
end
end TargetingGreen
end

section
open TargetingNoTransfers MeasureTheory Set
open Filter hiding mk
open scoped Topology
namespace TargetingGreen
noncomputable section
def coord {N : ℕ} (i : Fin N) : Pt N →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap

lemma vertex {N} (i : Fin N) : basisVec i ∈ simplex N := by
  constructor
  · intro j; simp [basisVec,mk]; split <;> norm_num
  · simp [basisVec,mk]

lemma dim_tan {N} [NeZero N] : Module.finrank ℝ (tangentSubspace N) = N-1 := by
  let f : Pt N →ₗ[ℝ] ℝ := ∑ i, coord i
  have hv (x : Pt N) : f x = ∑ i, x i := by simp [f,coord]
  have hn : f ≠ 0 := by
    intro h; have hh := hv (basisVec (0 : Fin N)); rw [h,(vertex 0).2] at hh; norm_num at hh
  have eqk : f.ker = tangentSubspace N := by ext; exact hv _ |>.congr_left
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [eqk] at hd; simp at hd; omega

def chart {N} (K : Submodule ℝ (Pt N)) (b : Pt N) (t : K) : Pt N := b+t
lemma chart_iso {N} (K : Submodule ℝ (Pt N)) (b : Pt N) : Isometry (chart K b) :=
  (isometry_add_left b).comp isometry_subtype_coe

lemma chart_range {N} (K : Submodule ℝ (Pt N)) (b θ : Pt N) :
    θ ∈ range (chart K b) ↔ θ-b ∈ K := by
  constructor
  · rintro ⟨t,rfl⟩; simpa [chart] using t.property
  · intro h; exact ⟨⟨θ-b,h⟩,by simp [chart]⟩

lemma chart_null {N} (K : Submodule ℝ (Pt N)) (b : Pt N) (L : Pt N →ₗ[ℝ] ℝ)
    (d : ℕ) (hd : Module.finrank ℝ K = d) {A : Set (Pt N)}
    (ha : A ⊆ range (chart K b)) (hz : ∀ x ∈ A, L x = 0)
    (hw : ∃ x ∈ range (chart K b), L x ≠ 0) : hausdorffNorm N d A = 0 := by
  subst d
  let F := chart K b
  let Z := {x : Pt N | L x = 0}
  have hmZ : MeasurableSet Z := (isClosed_eq L.continuous_of_finiteDimensional continuous_const).measurableSet
  let V : AffineSubspace ℝ K := {
    carrier := F ⁻¹' Z
    smul_vsub_vadd_mem' := by
      intro a x y z hx hy hz
      change L (b+x.val) = 0 at hx
      change L (b+y.val) = 0 at hy
      change L (b+z.val) = 0 at hz
      change L (b+ (a • (x.val-y.val) + z.val)) = 0
      simp only [map_add,map_smul,map_sub,smul_eq_mul] at *
      linear_combination a*hx-a*hy+hz }
  have hn : V ≠ ⊤ := by
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := hw
    intro h
    exact ht (show t ∈ V from h ▸ AffineSubspace.mem_top ℝ K t)
  have hi := chart_iso K b
  let d : ℝ := Module.finrank ℝ K
  have h0 : ((μH[d] : Measure (Pt N)).restrict (range F)) Z = 0 := by
    rw [← hi.map_hausdorffMeasure (.inl (by dsimp [d]; positivity)),Measure.map_apply hi.continuous.measurable hmZ]
    exact Measure.addHaar_affineSubspace _ V hn
  rw [Measure.restrict_apply hmZ] at h0
  unfold hausdorffNorm
  have hnull : μH[d] A = 0 := measure_mono_null (show A ⊆ Z ∩ range F from fun x hx => ⟨hz x hx,ha hx⟩) h0
  rw [Measure.smul_apply,hnull]; simp

lemma on_chart {N} [NeZero N] (b : Pt N) (hb : b ∈ hyperplane N) (θ : Pt N) :
    θ ∈ range (chart (tangentSubspace N) b) ↔ θ ∈ hyperplane N := by
  rw [chart_range]; change (∑ i, (θ i-b i) = 0) ↔ ∑ i, θ i = 1
  rw [Finset.sum_sub_distrib,show ∑ i, b i = 1 from hb]; exact sub_eq_zero

lemma null_hyperplane {N} [NeZero N] (L : Pt N →ₗ[ℝ] ℝ) {A : Set (Pt N)}
    (hA : A ⊆ hyperplane N) (hz : ∀ x ∈ A, L x = 0)
    (hw : ∃ x ∈ hyperplane N, L x ≠ 0) : volH N A = 0 := by
  let b := basisVec (0:Fin N)
  have hc := on_chart b (vertex 0).2
  exact chart_null _ b L _ dim_tan (fun x hx => (hc x).2 (hA hx)) hz
    (hw.imp fun x h => ⟨(hc x).2 h.1,h.2⟩)

def faceDir {N} (i : Fin N) := ((coord i).comp (tangentSubspace N).subtype).ker
def faceSpace {N} (i : Fin N) : Submodule ℝ (Pt N) :=
  (tangentSubspace N) ⊓ (coord i).ker
lemma face_dim {N} [NeZero N] (hN : 2 ≤ N) (i : Fin N) : Module.finrank ℝ (faceSpace i) = N-2 := by
  let f := (coord i).comp (tangentSubspace N).subtype
  obtain ⟨j,hj⟩ : ∃ j : Fin N, j ≠ i := by
    letI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    exact exists_ne i
  let v : tangentSubspace N := ⟨basisVec i-basisVec j,by
    change ∑ k, (basisVec i k-basisVec j k) = 0
    simp [Finset.sum_sub_distrib,(vertex i).2,(vertex j).2]⟩
  have hn : f ≠ 0 := by
    intro h; have hh := DFunLike.congr_fun h v
    change basisVec i i - basisVec j i = 0 at hh
    simp [basisVec,mk,hj.symm] at hh
  let e : f.ker ≃ₗ[ℝ] faceSpace i := {
    toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [e.finrank_eq,dim_tan] at hd; omega

lemma face_chart {N} (i : Fin N) (b : Pt N) (hb : b ∈ hyperplane N) (hbi : b i = 0) (θ : Pt N) :
    θ ∈ range (chart (faceSpace i) b) ↔ θ ∈ hyperplane N ∧ θ i = 0 := by
  rw [chart_range]
  change (∑ j, (θ j-b j) = 0) ∧ θ i-b i = 0 ↔ (∑ j, θ j = 1) ∧ θ i = 0
  rw [Finset.sum_sub_distrib,show ∑ i, b i = 1 from hb,hbi,sub_zero,sub_eq_zero]

lemma null_face {N} [NeZero N] (hN : 2 ≤ N) (i : Fin N) (L : Pt N →ₗ[ℝ] ℝ)
    {A : Set (Pt N)} (hA : ∀ x ∈ A, x ∈ hyperplane N ∧ x i = 0)
    (hz : ∀ x ∈ A, L x = 0) (hw : ∃ x, (x ∈ hyperplane N ∧ x i = 0) ∧ L x ≠ 0) :
    surf N A = 0 := by
  obtain ⟨b,hb,h⟩ := hw
  have hc := face_chart i b hb.1 hb.2
  exact chart_null _ b L _ (face_dim hN i) (fun x hx => (hc x).2 (hA x hx)) hz ⟨b,(hc b).2 hb,h⟩

lemma finite_simplex {N} [NeZero N] : IsFiniteMeasure ((volH N).restrict (simplex N)) := by
  let K := tangentSubspace N
  let b := basisVec (0:Fin N)
  let d : ℝ := Module.finrank ℝ K
  have hs : IsCompact (simplex N) := by
    have e : simplex N = mk '' stdSimplex ℝ (Fin N) := by
      ext θ; exact ⟨fun h => ⟨θ.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
    exact e ▸ (isCompact_stdSimplex ℝ (Fin N)).image (PiLp.continuous_toLp 2 _)
  have hi := chart_iso K b
  have hv := hi.map_hausdorffMeasure (d := d) (.inl (by dsimp [d]; positivity))
  have hsub : simplex N ⊆ range (chart K b) := fun x hx => (on_chart _ (vertex 0).2 x).2 hx.2
  have hf : μH[d] (simplex N) < ⊤ := by
    have hh := congrArg (fun m : Measure (Pt N) => m (simplex N)) hv
    simp only [Measure.map_apply hi.continuous.measurable hs.measurableSet,Measure.restrict_apply hs.measurableSet,
      inter_eq_left.mpr hsub] at hh
    rw [← hh]; exact (hi.isClosedEmbedding.isCompact_preimage hs).measure_lt_top
  constructor
  rw [Measure.restrict_apply_univ,volH,hausdorffNorm,Measure.smul_apply,smul_eq_mul]
  apply ENNReal.mul_lt_top _ (by simpa [d,K,dim_tan] using hf)
  exact ENNReal.div_lt_top (measure_ball_lt_top.ne) (by positivity)
end
end TargetingGreen
end

section
open TargetingNoTransfers MeasureTheory Set
open Filter hiding mk
namespace TargetingGreen
lemma compact_simplex (N : ℕ) : IsCompact (simplex N) := by
  have e : simplex N = mk '' stdSimplex ℝ (Fin N) := by
    ext θ; exact ⟨fun h => ⟨θ.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  exact e ▸ (isCompact_stdSimplex ℝ (Fin N)).image (PiLp.continuous_toLp 2 _)
def wall {N} (i : Fin N) : Set (Pt N) := {θ | θ i = 0}
lemma wall_closed {N} (i : Fin N) : IsClosed (wall i) := isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const
lemma dot_e {N} (i : Fin N) (θ : Pt N) : dot (basisVec i) θ = θ i := by
  simp [dot,basisVec,mk,ite_mul]
lemma poly_simplex {N} : polyRegion (simplexConstraints N) = simplex N := by
  ext θ; simp [polyRegion,simplexConstraints,dot_e,simplex,hyperplane,and_comm]
lemma simplex_wall {N} (i : Fin N) :
    polyRegion (simplexConstraints N) ∩ {θ | dot (simplexConstraints N i) θ = 0} = simplex N ∩ wall i := by
  simp [poly_simplex,simplexConstraints,dot_e,wall]
lemma walls_cover {N} (A : Set (Pt N)) (hA : A ⊆ simplex N) : (⋃ i, A ∩ wall i) = A ∩ relBoundary N := by
  ext θ; simp only [mem_iUnion,mem_inter_iff,relBoundary,mem_setOf_eq,wall]
  constructor
  · rintro ⟨i,h,hi⟩; exact ⟨h,hA h,i,hi⟩
  · rintro ⟨h,_,i,hi⟩; exact ⟨i,h,hi⟩

lemma walls_null {N} [NeZero N] (hN : 2 ≤ N) (A : Set (Pt N)) (hA : A ⊆ simplex N)
    {i j : Fin N} (hne : i ≠ j) : surf N ((A ∩ wall i) ∩ (A ∩ wall j)) = 0 := by
  apply null_face hN i (coord j) (fun _ hx => ⟨(hA hx.1.1).2,hx.1.2⟩) (fun _ hx => hx.2.2)
  exact ⟨basisVec j,⟨(vertex j).2,by simp [basisVec,mk,hne]⟩,by simp [coord,basisVec,mk]⟩

lemma normal_ae {N} [NeZero N] (hN : 2 ≤ N) (A : Set (Pt N)) (hA : A ⊆ simplex N) (hm : MeasurableSet A)
    (i : Fin N) : ∀ᵐ θ ∂(surf N).restrict (A ∩ wall i), outerConormal θ = conormalOf (basisVec i) := by
  classical
  have hs := hm.inter (wall_closed i).measurableSet
  have h (j : {j : Fin N // j ≠ i}) : ∀ᵐ θ ∂surf N, θ ∉ (A ∩ wall i) ∩ (A ∩ wall j.val) :=
    measure_eq_zero_iff_ae_notMem.mp (walls_null hN A hA j.property.symm)
  apply (ae_restrict_iff' hs).2
  filter_upwards [ae_all_iff.mpr h] with θ hθ ht
  have hsingle : Finset.univ.filter (fun k => θ k = 0) = {i} := by
    ext k; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hk; by_contra hn; exact hθ ⟨k,hn⟩ ⟨ht,ht.1,hk⟩
    · rintro rfl; exact ht.2
  simp [outerConormal,hsingle]

lemma boundary_integrals {N} [NeZero N] (hN : 2 ≤ N) (A : Set (Pt N)) (hA : A ⊆ simplex N)
    (hm : MeasurableSet A) (f : Pt N → Pt N → ℝ)
    (hi : ∀ i, IntegrableOn (fun θ => f θ (conormalOf (basisVec i))) (A ∩ wall i) (surf N)) :
    IntegrableOn (fun θ => f θ (outerConormal θ)) (A ∩ relBoundary N) (surf N) ∧
      (∫ θ in A ∩ relBoundary N, f θ (outerConormal θ) ∂surf N) =
        ∑ i, ∫ θ in A ∩ wall i, f θ (conormalOf (basisVec i)) ∂surf N := by
  have he (i : Fin N) : (fun θ => f θ (outerConormal θ)) =ᵐ[(surf N).restrict (A ∩ wall i)] (fun θ => f θ (conormalOf (basisVec i))) := (normal_ae hN A hA hm i).mono (fun θ hh => congrArg (f θ) hh)
  have hint (i : Fin N) := (hi i).congr_fun_ae (he i).symm
  have hUnion : IntegrableOn (fun θ => f θ (outerConormal θ)) (⋃ i, A ∩ wall i) (surf N) :=
    integrableOn_finite_iUnion.mpr hint
  rw [← walls_cover A hA]
  refine ⟨hUnion,?_⟩
  rw [integral_iUnion_ae (fun i => (hm.inter (wall_closed i).measurableSet).nullMeasurableSet)
    (fun i j hij => walls_null hN A hA hij) hUnion,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae (he i)

end TargetingGreen
end

section
open TargetingNoTransfers MeasureTheory Set
open Filter hiding mk
open scoped Topology ContDiff
namespace TargetingGreen
noncomputable section

def divG {N} (P : Primitives N) (c θ : Pt N) :=
  dot (P.grad θ) (W c θ) + P.g θ * divH (W c) θ
def density {N} (P : Primitives N) (c θ : Pt N) :=
  (P.lam θ - ∑ i,c i) * P.g θ + divG P c θ
def flux {N} (P : Primitives N) (c θ : Pt N) :=
  P.tr θ * dot (W c θ) (outerConormal θ)

lemma g_int {N} (P : Primitives N) (hP : P.Standing) : IntegrableOn P.g (simplex N) (volH N) := by
  by_contra hn; have := integral_undef hn; linarith [hP.2.2.1.1]

lemma divG_int {N} [NeZero N] (P : Primitives N) (hP : P.Standing) (c : Pt N) :
    IntegrableOn (divG P c) (simplex N) (volH N) := by
  letI := finite_simplex (N := N)
  have hg : IntegrableOn P.grad (simplex N) (volH N) :=
    memLp_one_iff_integrable.mp (hP.2.2.1.2.2.2.2.1.mono_exponent (by norm_num))
  apply Integrable.add _ ((g_int P hP).mul_continuousOn (cont_divW c).continuousOn (compact_simplex N))
  apply integrable_finsetSum
  intro j _
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hg
  apply IntegrableOn.mul_continuousOn (g := fun θ => P.grad θ j) hi _ (compact_simplex N)
  exact ((PiLp.continuous_apply 2 _ j).comp (smoothW c).continuous).continuousOn

lemma lamg_int {N} (P : Primitives N) (hP : P.Standing) :
    IntegrableOn (fun θ => P.lam θ * P.g θ) (simplex N) (volH N) := by
  obtain ⟨B,hB⟩ := hP.2.2.2.2.2.2.1
  apply (g_int P hP).bdd_mul hP.2.2.2.2.1.aestronglyMeasurable (c := B)
  filter_upwards [ae_restrict_mem (μ := volH N) (compact_simplex N).measurableSet] with θ hθ
  simpa [Real.norm_eq_abs,abs_of_nonneg (hP.2.2.2.2.2.1 θ hθ)] using hB θ hθ

lemma dens_int {N} [NeZero N] (P : Primitives N) (hP : P.Standing) (c : Pt N) :
    IntegrableOn (density P c) (simplex N) (volH N) := by
  change IntegrableOn (fun θ => (P.lam θ-∑ i,c i)*P.g θ+divG P c θ) _ _
  simpa [sub_mul,Pi.add_def,Pi.sub_def] using ((lamg_int P hP).sub ((g_int P hP).const_mul (∑ i,c i))).add (divG_int P hP c)

lemma face_flux_int {N} (P : Primitives N) (hP : P.Standing) (c : Pt N) (i : Fin N) :
    IntegrableOn (fun θ => P.tr θ * dot (W c θ) (conormalOf (basisVec i))) (simplex N ∩ wall i) (surf N) := by
  have h := hP.2.2.2.1.1.1 i
  rw [simplex_wall] at h
  apply h.mul_continuousOn _ ((compact_simplex N).inter_right (wall_closed i))
  unfold dot W; fun_prop

lemma flux_int {N} [NeZero N] (P : Primitives N) (hP : P.Standing) (c : Pt N) :
    IntegrableOn (flux P c) (relBoundary N) (surf N) := by
  have hsub : relBoundary N ⊆ simplex N := fun _ hx => hx.1
  have hb := (boundary_integrals hP.1 (simplex N) Subset.rfl (compact_simplex N).measurableSet
    (fun θ v => P.tr θ * dot (W c θ) v) (face_flux_int P hP c)).1
  rwa [inter_eq_right.mpr hsub] at hb

lemma green_lip {N} [NeZero N] (P : Primitives N) (hP : P.Standing) (c : Pt N)
    (U : Pt N → ℝ) {K : NNReal} (hu : LipschitzOnWith K U (simplex N)) :
    (∫ θ in simplex N, U θ * divG P c θ ∂volH N) +
      (∫ θ in simplex N, P.g θ * dot (gradH U θ) (W c θ) ∂volH N) =
      ∫ θ in relBoundary N, U θ * flux P c θ ∂surf N := by
  obtain ⟨F,hsmooth,hbound,hlim,hd,hgd⟩ := chart_smoothing hu
  have hS := compact_simplex N
  have hm := hS.measurableSet
  have hsub : relBoundary N ⊆ simplex N := fun _ h => h.1
  have hmb : MeasurableSet (relBoundary N) := by
    have e := walls_cover (simplex N) Subset.rfl
    rw [inter_eq_right.mpr hsub] at e
    rw [← e]; exact MeasurableSet.iUnion fun i => hm.inter (wall_closed i).measurableSet
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hu.continuousOn
  have test {A : Set (Pt N)} (hA : A ⊆ simplex N) (hM : MeasurableSet A)
      {μ : Measure (Pt N)} {g : Pt N → ℝ} (hi : IntegrableOn g A μ) :
      Tendsto (fun n => ∫ θ in A, F n θ*g θ ∂μ) atTop (𝓝 (∫ θ in A, U θ*g θ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun θ => (K+C)*‖g θ‖)
      (fun n => (hsmooth n).continuous.aestronglyMeasurable.mul hi.1) (hi.norm.const_mul _)
    · intro n; filter_upwards [ae_restrict_mem (μ := μ) hM] with θ ht
      change ‖F n θ * g θ‖ ≤ _
      rw [norm_mul]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have htri := dist_triangle (F n θ) (U θ) 0
      simp only [dist_zero_right] at htri
      exact htri.trans (add_le_add (hbound n θ (hA ht)) (hC θ (hA ht)))
    · filter_upwards [ae_restrict_mem (μ := μ) hM] with θ ht
      exact (hlim θ (hA ht)).mul tendsto_const_nhds
  have hy := divG_int P hP c
  have hg := g_int P hP
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (smoothW c).continuous.continuousOn
  let D (n : ℕ) (θ : Pt N) := fderiv ℝ (F n) θ (W c θ)
  have hDc (n : ℕ) : Continuous (D n) :=
    Continuous.clm_apply ((hsmooth n).continuous_fderiv (by simp)) (smoothW c).continuous
  have hDI (n : ℕ) := hg.mul_continuousOn (hDc n).continuousOn hS
  have dh : Tendsto (fun n => ∫ θ in simplex N, P.g θ * D n θ ∂volH N) atTop
      (𝓝 (∫ θ in simplex N, P.g θ * dot (gradH U θ) (W c θ) ∂volH N)) := by
    apply tendsto_integral_of_dominated_convergence (fun θ => ‖P.g θ‖*(K*M))
      (fun n => (hDI n).1) (hg.norm.mul_const _)
    · intro n; filter_upwards [ae_restrict_mem (μ := volH N) hm] with θ ht
      rw [norm_mul]; gcongr
      exact (hd n θ _ (W_tan _ _ ht.2)).trans (mul_le_mul_of_nonneg_left (hM θ ht) K.coe_nonneg)
    · filter_upwards [ae_restrict_mem (μ := volH N) hm,hgd] with θ ht hθ
      exact tendsto_const_nhds.mul (hθ _ (W_tan _ _ ht.2))
  have h1 := (test Subset.rfl hm hy).add dh
  have h2 := test hsub hmb (flux_int P hP c)
  apply tendsto_nhds_unique h1
  apply h2.congr (fun n => ?_)
  have he := green_smooth hP.2.2.2.1.1 c (F n) (hsmooth n)
  have hi (i : Fin N) := (face_flux_int P hP c i).continuousOn_mul
    (hsmooth n).continuous.continuousOn (hS.inter_right (wall_closed i))
  have hb := (boundary_integrals hP.1 (simplex N) Subset.rfl hm
    (fun θ v => F n θ * (P.tr θ * dot (W c θ) v)) hi).2
  rw [inter_eq_right.mpr hsub] at hb
  simp only [poly_simplex] at he
  change (∫ θ in relBoundary N, F n θ * flux P c θ ∂surf N) = _ 
  unfold flux
  rw [hb,← integral_add ((hy.continuousOn_mul (hsmooth n).continuous.continuousOn hS)) (hDI n)]
  simpa [divG,D,mul_assoc,simplexConstraints,dot_e,wall] using he.symm
end
end TargetingGreen
end

section
open TargetingNoTransfers MeasureTheory Set
open scoped Topology ContDiff
namespace TargetingGreen
noncomputable section
lemma best {N} (q θ : Pt N) (i : Fin N) : θ i*q i ≤ Upure q θ :=
  le_ciSup (Finite.bddAbove_range fun j => θ j*q j) i

lemma realize {N} [Nonempty (Fin N)] (q θ : Pt N) :
    ∃ i, Upure q θ = θ i*q i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => θ k*q k) Finset.univ_nonempty
  exact ⟨i,le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ _)) (best q θ i)⟩

lemma cont_pure {N} [Nonempty (Fin N)] (q : Pt N) : Continuous (Upure q) := by
  change Continuous (fun θ : Pt N => ⨆ i, θ i*q i)
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ fun i _ => (PiLp.continuous_apply 2 _ i).mul continuous_const

lemma positive_pure {N} {q θ : Pt N} (hq : ∀ i, 0 < q i) (ht : θ ∈ simplex N) :
    0 < Upure q θ := by
  have h : ∃ i, 0 < θ i := by
    by_contra! hn
    have hz (i) := le_antisymm (hn i) (ht.1 i)
    have := ht.2; simp [hz] at this
  obtain ⟨i,hi⟩ := h
  exact (mul_pos hi (hq i)).trans_le (best q θ i)

lemma mem_region {N} [Nonempty (Fin N)] {q θ : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    θ ∈ region q i ↔ θ ∈ simplex N ∧ Upure q θ = θ i*q i := by
  let m := ∑ j, 1/q j
  have hm : 0 < m := Finset.sum_pos (fun j _ => one_div_pos.mpr (hq j)) Finset.univ_nonempty
  have hratio (k) : theta0 q k / theta0 q i = q i/q k := by
    change (1/q k/m)/(1/q i/m)=_; field_simp [hm.ne',(hq k).ne',(hq i).ne']
  constructor
  · rintro ⟨ht,hi,_,hc⟩
    refine ⟨ht,le_antisymm (ciSup_le fun k => ?_) (best q θ i)⟩
    rcases eq_or_ne k i with rfl|hk
    · rfl
    have h := hc k hk
    rw [hratio] at h
    linarith only [(div_le_div_iff₀ hi (hq k)).mp h]
  · rintro ⟨ht,he⟩
    have hi : 0 < θ i := pos_of_mul_pos_left (he ▸ positive_pure hq ht) (hq i).le
    refine ⟨ht,hi,div_pos (one_div_pos.mpr (hq i)) hm,?_⟩
    intro k _
    rw [hratio,div_le_div_iff₀ hi (hq k)]
    linarith only [(best q θ k).trans_eq he]

lemma compact_region {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    IsCompact (region q i) := by
  have he : region q i = simplex N ∩ {θ | Upure q θ = θ i*q i} := Set.ext fun _ => mem_region hq i
  rw [he]; exact (compact_simplex N).inter_right (isClosed_eq (cont_pure _) (by fun_prop))

def normal {N} (q : Pt N) (i j : Fin N) := q i • basisVec i-q j • basisVec j
lemma normal_dot {N} (q θ : Pt N) (i j : Fin N) : dot (normal q i j) θ = q i*θ i-q j*θ j := by
  simp [normal,dot,basisVec,mk,sub_mul,mul_assoc,mul_ite,ite_mul,Finset.sum_sub_distrib]
lemma dot_comm {N} (v w : Pt N) : dot v w = dot w v := by simp [dot,mul_comm]
lemma regpoly {N} [NeZero N] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    polyRegion (regionConstraints q i) = region q i := by
  ext θ
  rw [mem_region hq]
  constructor
  · rintro ⟨ht,hh⟩
    refine ⟨⟨fun j => by simpa [regionConstraints,dot_e] using hh (.inl j),ht⟩,
      le_antisymm (ciSup_le fun j => ?_) (best q θ i)⟩
    rcases eq_or_ne j i with rfl|hj; · rfl
    have h := hh (.inr ⟨j,hj⟩)
    change 0 ≤ dot (normal q i j) θ at h; rw [normal_dot] at h; linarith
  · rintro ⟨ht,he⟩
    refine ⟨ht.2,?_⟩
    rintro (j|⟨j,hj⟩)
    · simpa [regionConstraints,dot_e] using ht.1 j
    · change 0 ≤ dot (normal q i j) θ
      rw [normal_dot]; linarith only [(best q θ j).trans_eq he]

lemma tie_region {N} [NeZero N] {q : Pt N} (hq : ∀ i, 0 < q i) (i j : Fin N) :
    region q i ∩ {θ | dot (normal q i j) θ = 0} = region q i ∩ region q j := by
  ext θ; simp only [mem_inter_iff,mem_setOf_eq,normal_dot,sub_eq_zero]
  rw [mem_region hq,mem_region hq]; grind [mul_comm]

lemma normal_norm {N} [NeZero N] (q : Pt N) {i j : Fin N} (hij : i ≠ j) :
    ‖projTH (normal q i j)‖ = Real.sqrt (q i^2+q j^2-(q i-q j)^2/N) := by
  let a := normal q i j
  let C := (q i-q j)/(N:ℝ)
  have hsum : ∑ l, a l = q i-q j := by
    simp [a,normal,basisVec,mk,mul_ite,Finset.sum_sub_distrib]
  have sq (k : Fin N) : a k ^ 2 = (if k = i then q i^2 else 0)+(if k = j then q j^2 else 0) := by
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [a,normal,basisVec,mk]
  have sqsum : ∑ k, a k^2 = q i^2+q j^2 := by simp_rw [sq]; simp [Finset.sum_add_distrib]
  have eqn : ‖projTH a‖^2 = q i^2+q j^2-(q i-q j)^2/N := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hp (k : Fin N) : (projTH a k)^2 = a k^2 - 2*C*a k+C^2 := by
      simp [projTH,ones,mk,hsum,C]; ring
    simp_rw [hp]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sqsum,hsum]
    simp [C]; field_simp; ring
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt eqn)

lemma interface_flux {N} [NeZero N] (q c θ : Pt N) {i j : Fin N} (hij : i ≠ j)
    (ht : θ ∈ hyperplane N) (htie : q i*θ i = q j*θ j) :
    dot (W c θ) (conormalOf (normal q i j)) =
      (q j*c j-q i*c i)/Real.sqrt (q i^2+q j^2-(q i-q j)^2/N) := by
  let a := normal q i j
  have prod (v w : Pt N) : dot v (projTH w) = dot v w -
      ((∑ k, w k)/N)*(∑ k, v k) := by
    simp [projTH,ones,mk,dot,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_comm]; rw [← Finset.mul_sum,mul_comm]
  have e : dot (W c θ) (projTH a) = q i*c i - q j*c j := by
    rw [prod,show ∑ k, W c θ k = 0 from W_tan _ _ ht,mul_zero,sub_zero,dot_comm,normal_dot]
    change q i*(c i-(∑ l,c l)*θ i)-q j*(c j-(∑ l,c l)*θ j) = _
    linear_combination -(∑ l,c l)*htie
  have f : dot (W c θ) (conormalOf a) = -‖projTH a‖⁻¹ * dot (W c θ) (projTH a) := by
    simp [conormalOf,dot,Finset.mul_sum,mul_left_comm,mul_assoc]
  rw [f,e,normal_norm q hij]; ring

end
end TargetingGreen
end

section
open TargetingNoTransfers MeasureTheory Set
open Filter hiding mk
open scoped Topology
namespace TargetingGreen
noncomputable section
lemma bd_meas (N : ℕ) : MeasurableSet (relBoundary N) := by
  have h := walls_cover (simplex N) Subset.rfl
  rw [inter_eq_right.mpr (show relBoundary N ⊆ simplex N from fun _ hx => hx.1)] at h
  rw [← h]; exact MeasurableSet.iUnion fun i => (compact_simplex N).measurableSet.inter (wall_closed i).measurableSet

def Bulk (N : ℕ) := (volH N).restrict (simplex N)
def Edge (N : ℕ) := (surf N).restrict (relBoundary N)

lemma generic_types {N} [NeZero N] (hN : 2 ≤ N) {q : Pt N} (hq : ∀ i, 0 < q i)
    (μ : Measure (Pt N)) (hμ : μ = Bulk N ∨ μ = Edge N) :
    ∀ᵐ θ ∂μ, θ ∈ simplex N ∧ ∀ i j : Fin N, i ≠ j → q i*θ i ≠ q j*θ j := by
  have hm := (compact_simplex N).measurableSet
  have ha : ∀ᵐ θ ∂μ, θ ∈ simplex N := by
    rcases hμ with rfl|rfl; exact ae_restrict_mem hm
    exact (ae_restrict_mem (μ := surf N) (bd_meas N)).mono fun _ h => h.1
  apply ha.and
  apply ae_all_iff.mpr; intro i; apply ae_all_iff.mpr; intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h => False.elim (h hij)
  let L := q i • coord i - q j • coord j
  let Z := {θ : Pt N | q i*θ i = q j*θ j}
  have hmZ : MeasurableSet Z := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hl (θ : Pt N) (h : θ ∈ Z) : L θ = 0 := sub_eq_zero.mpr h
  have hwi : L (basisVec i) ≠ 0 := by simp [L,coord,basisVec,mk,(Ne.symm hij),(hq i).ne']
  have hwj : L (basisVec j) ≠ 0 := by simp [L,coord,basisVec,mk,hij,(hq j).ne']
  suffices hn : μ Z = 0 from (measure_eq_zero_iff_ae_notMem.mp hn).mono fun _ hh _ => hh
  rcases hμ with rfl|rfl
  · rw [Bulk,Measure.restrict_apply hmZ]
    exact null_hyperplane L (fun _ h => h.2.2) (fun _ h => hl _ h.1) ⟨_,(vertex i).2,hwi⟩
  · rw [Edge,Measure.restrict_apply hmZ]
    let S (k : Fin N) := Z ∩ (simplex N ∩ wall k)
    apply measure_mono_null (t := ⋃ k, S k)
    · rintro θ ⟨hz,ht,k,hk⟩; exact mem_iUnion.mpr ⟨k,hz,ht,hk⟩
    apply measure_iUnion_null; intro k
    apply null_face hN k L (fun _ h => ⟨h.2.1.2,h.2.2⟩) (fun _ h => hl _ h.1)
    by_cases hk : k = i
    · subst k; exact ⟨_,⟨(vertex j).2,by simp [basisVec,mk,hij]⟩,hwj⟩
    · exact ⟨_,⟨(vertex i).2,by simp [basisVec,mk,hk]⟩,hwi⟩

def uniqueRegion {N} (q θ : Pt N) (i : Fin N) := θ ∈ region q i ∧ ∀ j, j ≠ i → θ ∉ region q j
lemma unique_region_ae {N} [NeZero N] (hN : 2 ≤ N) {q : Pt N} (hq : ∀ i, 0 < q i)
    {μ : Measure (Pt N)} (hμ : μ = Bulk N ∨ μ = Edge N) :
    ∀ᵐ θ ∂μ, ∃ i, uniqueRegion q θ i := by
  filter_upwards [generic_types hN hq μ hμ] with θ ⟨ht,hh⟩
  obtain ⟨i,hi⟩ := realize q θ
  refine ⟨i,(mem_region hq i).2 ⟨ht,hi⟩,fun j hj h => hh j i hj ?_⟩
  have hj' := ((mem_region hq j).1 h).2
  linarith only [hi,hj']

lemma star_unique {N} [NeZero N] {q θ : Pt N} {i : Fin N} (hq : ∀ i, 0 < q i)
    (hu : uniqueRegion q θ i) : thetaStar q θ = θ i := by
  classical
  let s := Finset.univ.filter (fun k => ∀ l, θ l*q l ≤ θ k*q k)
  have hs : s = {i} := by
    ext k
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hk; by_contra hn; exact hu.2 k hn ((mem_region hq k).2 ⟨hu.1.1,le_antisymm (ciSup_le hk) (best q θ k)⟩)
    · rintro rfl; exact fun l => (best q θ l).trans_eq ((mem_region hq k).1 hu.1).2
  have hn : s.Nonempty := hs ▸ Finset.singleton_nonempty _
  have hm : s.min' hn = i := Finset.mem_singleton.mp (hs ▸ s.min'_mem hn)
  unfold thetaStar; rw [dif_pos hn,hm]

lemma sum_regions {N} [NeZero N] {q : Pt N} (hq : ∀ i, 0 < q i) (hN : 2 ≤ N)
    {μ : Measure (Pt N)} (hμ : μ = Bulk N ∨ μ = Edge N) (f : Pt N → ℝ)
    (g : Fin N → Pt N → ℝ) (hint : ∀ i, IntegrableOn (g i) (region q i) μ)
    (he : ∀ θ i, uniqueRegion q θ i → f θ = g i θ) :
    ∫ θ, f θ ∂μ = ∑ i, ∫ θ in region q i, g i θ ∂μ := by
  classical
  have hm (i : Fin N) := (compact_region hq i).measurableSet
  have hae : f =ᵐ[μ] fun θ => ∑ i, (region q i).indicator (g i) θ := by
    filter_upwards [unique_region_ae hN hq hμ] with θ ⟨i,hi⟩
    rw [Finset.sum_eq_single i,indicator_of_mem hi.1,he _ _ hi]
    · intro j _ hj; exact indicator_of_notMem (hi.2 j hj) _
    · simp
  rw [integral_congr_ae hae,integral_finsetSum _ fun i _ => (hint i).integrable_indicator (hm i)]
  simp [integral_indicator,hm]
end
end TargetingGreen
end

section
open TargetingNoTransfers TargetingGreen MeasureTheory Set
open Filter hiding mk
namespace TargetingRent
noncomputable section
private lemma balance {X : Type*} [MeasurableSpace X] (F G : Measure X)
    [IsFiniteMeasure F] [IsFiniteMeasure G] :
    (F-G)+G = (G-F)+F := by
  apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
  rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
  have h := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := F) (ν := G)
  simpa [add_comm] using (sub_eq_sub_iff_add_eq_add.mp h).symm

private lemma sint_diff {X : Type*} [MeasurableSpace X] (f : X → ℝ) {F G : Measure X}
    [IsFiniteMeasure F] [IsFiniteMeasure G] (hF : Integrable f F) (hG : Integrable f G) :
    (∫ x, f x ∂(G-F)) - (∫ x, f x ∂(F-G)) = (∫ x, f x ∂G)-(∫ x, f x ∂F) := by
  have h := congrArg (fun μ : Measure X => ∫ x, f x ∂μ) (balance F G)
  simp only [integral_add_measure (hF.mono_measure Measure.sub_le) hG,
    integral_add_measure (hG.mono_measure Measure.sub_le) hF] at h
  linarith

private def chosen {N} (q : Pt N) (j : Fin N) : Set (Pt N) :=
  {θ | θ ∈ region q j ∧ ∀ k, k < j → θ ∉ region q k}

private lemma chosen_meas {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (j : Fin N) :
    MeasurableSet (chosen q j) := by
  have he : chosen q j = region q j ∩ ⋂ k : {k : Fin N // k < j}, (region q k.1)ᶜ := by
    ext; simp [chosen]
  rw [he]; exact (compact_region hq j).measurableSet.inter
    (MeasurableSet.iInter fun k => (compact_region hq k.1).measurableSet.compl)

private lemma chosen_unique {N} [Nonempty (Fin N)] {q θ : Pt N} (hq : ∀ i, 0 < q i)
    (ht : θ ∈ simplex N) : ∃! j, θ ∈ chosen q j := by
  classical
  let s := Finset.univ.filter (fun k => θ ∈ region q k)
  have hem (k) : k ∈ s ↔ θ ∈ region q k := by simp [s]
  obtain ⟨k,hk⟩ := realize q θ
  have hn : s.Nonempty := ⟨k,(hem _).2 ((mem_region hq _).2 ⟨ht,hk⟩)⟩
  let j := s.min' hn
  have hj := (hem _).1 (s.min'_mem hn)
  have hmin (l) (hl : θ ∈ region q l) : j ≤ l := s.min'_le l ((hem _).2 hl)
  refine ⟨j,⟨hj,fun l hl hv => hl.not_ge (hmin l hv)⟩,?_⟩
  intro l hl
  exact le_antisymm (le_of_not_gt fun hjl => hl.2 j hjl hj) (hmin l hl.1)

private lemma signed_support {X : Type*} [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s)
    {μ : SignedMeasure X} (hμ : μ.restrict sᶜ = 0) :
    (∀ᵐ x ∂μ.toJordanDecomposition.posPart, x ∈ s) ∧ (∀ᵐ x ∂μ.toJordanDecomposition.negPart, x ∈ s) := by
  let p := μ.toJordanDecomposition.posPart
  let n := μ.toJordanDecomposition.negPart
  have eqs : p.toSignedMeasure - n.toSignedMeasure = μ := μ.toSignedMeasure_toJordanDecomposition
  have h := hμ
  rw [← eqs,VectorMeasure.restrict_sub,VectorMeasure.restrict_toSignedMeasure hs.compl,
    VectorMeasure.restrict_toSignedMeasure hs.compl,sub_eq_zero,Measure.toSignedMeasure_eq_toSignedMeasure_iff] at h
  have ms := ((μ.toJordanDecomposition.mutuallySingular.restrict sᶜ).symm.restrict sᶜ).symm
  change p.restrict sᶜ ⟂ₘ n.restrict sᶜ at ms
  rw [← h,Measure.MutuallySingular.self_iff] at ms
  exact ⟨ae_iff.mpr (Measure.restrict_eq_zero.mp ms),ae_iff.mpr (Measure.restrict_eq_zero.mp (h ▸ ms))⟩

private lemma star_choice {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i)
    {x : Pt N} {j : Fin N} (hj : x ∈ chosen q j) : thetaStar q x = x j := by
  classical
  let s := Finset.univ.filter (fun i => ∀ k, x k*q k ≤ x i*q i)
  have hem (k) : k ∈ s ↔ x ∈ region q k := by
    rw [mem_region hq]
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hj.1.1]
    exact ⟨fun h => le_antisymm (ciSup_le h) (best q x k), fun h l => (best q x l).trans_eq h⟩
  have hn : s.Nonempty := ⟨j,(hem j).2 hj.1⟩
  have hmin : s.min' hn = j := le_antisymm (s.min'_le _ ((hem j).2 hj.1))
    (le_of_not_gt (fun hl => hj.2 _ hl ((hem _).1 (s.min'_mem _))))
  unfold thetaStar
  rw [dif_pos hn,hmin]

private lemma invStarOn {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) :
    Measurable (fun θ : simplex N => (thetaStar q θ.val)⁻¹) ∧
      ∃ D : ℝ, ∀ θ : simplex N, |(thetaStar q θ.val)⁻¹| ≤ D := by
  classical
  have sel (θ : simplex N) : (thetaStar q θ.val)⁻¹ =
      ∑ j, ((chosen q j).indicator (fun x : Pt N => (x j)⁻¹)) θ.val := by
    obtain ⟨j,hj,he⟩ := chosen_unique hq θ.property
    rw [star_choice hq hj,Finset.sum_eq_single j]
    · rw [indicator_of_mem hj]
    · intro k _ hn; exact indicator_of_notMem (fun hk => hn (he k hk)) _
    · simp
  constructor
  · simp_rw [sel]
    exact Finset.measurable_sum _ fun j _ =>
      (Measurable.indicator (by fun_prop) (chosen_meas hq j)).comp measurable_subtype_coe
  · have bdd (j : Fin N) := (compact_region hq j).bddAbove_image
      (show ContinuousOn (fun θ : Pt N => |(θ j)⁻¹|) (region q j) from
        ((PiLp.continuous_apply 2 _ j).continuousOn.inv₀ (fun _ h => h.2.1.ne')).abs)
    choose M hM using bdd
    refine ⟨⨆ j, M j,fun θ => ?_⟩
    obtain ⟨j,hj,_⟩ := chosen_unique hq θ.property
    rw [star_choice hq hj]
    exact (hM j (mem_image_of_mem _ hj.1)).trans (le_ciSup (Finite.bddAbove_range M) j)

private lemma rent_supp {N} (P : Primitives N) (q : Pt N) :
    (rentMeasure P q).restrict (simplex N)ᶜ = 0 := by
  have hs := (compact_simplex N).measurableSet
  have hb {A : Set (Pt N)} (hA : A ⊆ simplex N) (ν : Measure (Pt N)) (f : Pt N → ℝ) :
      ((ν.restrict A).withDensityᵥ f).restrict (simplex N)ᶜ = 0 := by
    ext T hT
    rw [VectorMeasure.restrict_apply _ hs.compl hT,VectorMeasure.zero_apply]
    have hn : (ν.restrict A) (T ∩ (simplex N)ᶜ) = 0 := by
      rw [Measure.restrict_apply (hT.inter hs.compl)]
      have he : T ∩ (simplex N)ᶜ ∩ A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro _ h; exact h.1.2 (hA h.2)
      rw [he,measure_empty]
    apply (ν.restrict A).withDensityᵥ_absolutelyContinuous f
    rwa [Measure.toENNRealVectorMeasure_apply_measurable (hT.inter hs.compl)]
  unfold rentMeasure
  rw [VectorMeasure.restrict_sub,hb Subset.rfl,hb (fun _ h => h.1),sub_self]

private def posM {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) := μ.withDensity (fun x => ENNReal.ofReal (f x))

private lemma signed_density_test {N} {m n : Measure (Pt N)} {u v F : Pt N → ℝ}
    (hu : Integrable u m) (hv : Integrable v n) (hf : Measurable F) (K : ℝ) (hK : ∀ x, ‖F x‖ ≤ K) :
    sint (m.withDensityᵥ u - n.withDensityᵥ v) F = (∫ x, F x * u x ∂m) - ∫ x, F x*v x ∂n := by
  haveI := isFiniteMeasure_withDensity_ofReal hu.2
  haveI := isFiniteMeasure_withDensity_ofReal hu.neg.2
  haveI := isFiniteMeasure_withDensity_ofReal hv.2
  haveI := isFiniteMeasure_withDensity_ofReal hv.neg.2
  let A := posM m u + posM n (-v)
  let B := posM m (-u) + posM n v
  letI : IsFiniteMeasure A := by dsimp [A,posM]; infer_instance
  letI : IsFiniteMeasure B := by dsimp [B,posM]; infer_instance
  have hi (ν : Measure (Pt N)) [IsFiniteMeasure ν] : Integrable F ν :=
    Integrable.of_bound hf.aestronglyMeasurable _ (ae_of_all _ hK)
  have eq : m.withDensityᵥ u - n.withDensityᵥ v = A.toSignedMeasure-B.toSignedMeasure := by
    rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hu,
      withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hv]
    dsimp only [A,B,posM]; simp only [Measure.toSignedMeasure_add,Pi.neg_apply]; abel
  have pair {μ : Measure (Pt N)} {g : Pt N → ℝ} (hg : Integrable g μ) :
      (∫ x, F x ∂posM μ g) - (∫ x, F x ∂posM μ (-g)) = ∫ x, F x*g x ∂μ := by
    let part (z : ℝ) := max z 0
    have ev {g' : Pt N → ℝ} (h : Integrable g' μ) :
        (∫ x, F x ∂posM μ g') = ∫ x, F x*part (g' x) ∂μ := by
      unfold posM; rw [integral_withDensity_eq_integral_toReal_smul₀ h.1.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae; filter_upwards with x
      simp [part,ENNReal.toReal_ofReal',mul_comm]
    have ip {g' : Pt N → ℝ} (h : Integrable g' μ) : Integrable (fun x => F x*part (g' x)) μ :=
      (h.pos_part).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hK)
    rw [ev hg,ev hg.neg,← integral_sub (ip hg) (ip hg.neg)]
    apply integral_congr_ae; filter_upwards with x
    change F x*max (g x) 0-F x*max (-g x) 0 = _
    rcases le_total 0 (g x) with h|h <;> simp [h,neg_nonpos.mpr,neg_nonneg.mpr]
  rw [eq,sint,Measure.toJordanDecomposition_toSignedMeasure_sub]
  change (∫ x, F x ∂(A-B)) - (∫ x, F x ∂(B-A)) = _
  rw [sint_diff _ (hi B) (hi A)]
  dsimp only [A,B,posM]
  rw [integral_add_measure (hi _) (hi _),integral_add_measure (hi _) (hi _)]
  have hm := pair hu; have hn := pair hv
  dsimp only [posM,Pi.neg_apply] at hm hn ⊢; linarith

private lemma star_properties {N} [NeZero N] {q : Pt N} (hq : ∀ i, 0 < q i) :
    Measurable (fun x : simplex N => thetaStar q x.val) ∧
      ∀ x ∈ simplex N, 0 < thetaStar q x ∧ thetaStar q x ≤ 1 := by
  refine ⟨by simpa [Pi.inv_def] using (invStarOn hq).1.inv,?_⟩
  intro x hx; obtain ⟨i,hi,_⟩ := chosen_unique hq hx
  rw [star_choice hq hi]
  exact ⟨hi.1.2.1,(Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans_eq hx.2⟩

private lemma meas_on {N} {f : Pt N → ℝ} (h : Measurable (fun θ : simplex N => f θ.val)) :
    Measurable ((simplex N).indicator f) := by
  apply measurable_of_restrict_of_restrict_compl (compact_simplex N).measurableSet
  · simpa [Set.restrict_def] using h
  · have e : ((simplex N)ᶜ).domRestrict ((simplex N).indicator f) = fun _ => 0 := by
      funext x; exact indicator_of_notMem x.property f
    rw [e]; exact measurable_const

lemma rentD_eq {N} (P : Primitives N) (q θ : Pt N) :
    rentDensity P q θ = thetaStar q θ * density P (costVec P q) θ := by
  unfold rentDensity
  rw [TargetingGreen.dot_comm (costField P q θ)]
  rfl

lemma int_rents {N} [NeZero N] (P : Primitives N) (hP : P.Standing) {q : Pt N} (hq : ∀ i, 0 < q i) :
    Integrable (rentDensity P q) (Bulk N) ∧ Integrable (rentBoundaryDensity P q) (Edge N) := by
  have hs := star_properties hq
  have hm := meas_on hs.1
  have bound {A : Set (Pt N)} (hA : A ⊆ simplex N) (hA' : MeasurableSet A) (ν : Measure (Pt N))
      (g : Pt N → ℝ) (hi : IntegrableOn g A ν) :
      IntegrableOn (fun θ => thetaStar q θ*g θ) A ν := by
    have hae := ae_restrict_mem (μ := ν) hA'
    have hh := hm.aestronglyMeasurable.congr (μ := ν.restrict A) (hae.mono fun x hx => indicator_of_mem (hA hx) _)
    apply hi.bdd_mul hh (c := 1)
    exact hae.mono fun x hx => by simpa [Real.norm_eq_abs,abs_of_pos (hs.2 x (hA hx)).1] using (hs.2 x (hA hx)).2
  constructor
  · change Integrable (fun θ => rentDensity P q θ) _
    simp_rw [rentD_eq]
    exact bound Subset.rfl (compact_simplex N).measurableSet _ _ (dens_int P hP (costVec P q))
  · exact bound (fun _ h => h.1) (bd_meas N) _ _ (flux_int P hP (costVec P q))

lemma rent_test {N} [NeZero N] (P : Primitives N) (hP : P.Standing) {q : Pt N} (hq : ∀ i, 0 < q i)
    (U : Pt N → ℝ) (hU : ContinuousOn U (simplex N)) :
    sint (rentMeasure P q) (fun θ => U θ / thetaStar q θ) =
      (∫ θ, U θ * density P (costVec P q) θ ∂Bulk N) -
      ∫ θ, U θ * flux P (costVec P q) θ ∂Edge N := by
  let f (x : Pt N) := U x / thetaStar q x
  let F := (simplex N).indicator f
  have hs := star_properties hq
  have hm : Measurable F := meas_on (hU.restrict.measurable.div hs.1)
  obtain ⟨C,hC⟩ := (compact_simplex N).exists_bound_of_continuousOn hU
  obtain ⟨D,hD⟩ := (invStarOn hq).2
  have hF (x : Pt N) : ‖F x‖ ≤ max (C*D) 0 := by
    by_cases hx : x ∈ simplex N
    · rw [show F x = f x from indicator_of_mem hx _,show f x = U x*(thetaStar q x)⁻¹ from div_eq_mul_inv ..,norm_mul]
      exact (mul_le_mul (hC x hx) (hD ⟨x,hx⟩) (abs_nonneg _) ((norm_nonneg _).trans (hC x hx))).trans (le_max_left ..)
    · simp [F,indicator_of_notMem hx]
  obtain ⟨hp,hn⟩ := signed_support (compact_simplex N).measurableSet (rent_supp P q)
  have hsig : sint (rentMeasure P q) f = sint (rentMeasure P q) F := by
    unfold sint; rw [integral_congr_ae (hp.mono (fun x hx => (indicator_of_mem hx f).symm)),
      integral_congr_ae (hn.mono (fun x hx => (indicator_of_mem hx f).symm))]
  change sint (rentMeasure P q) f = _
  rw [hsig]
  obtain ⟨hi,hj⟩ := int_rents P hP hq
  change sint ((Bulk N).withDensityᵥ (rentDensity P q) - (Edge N).withDensityᵥ (rentBoundaryDensity P q)) F = _
  rw [signed_density_test hi hj hm _ hF]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volH N) (compact_simplex N).measurableSet] with x hx
    change (simplex N).indicator f x * rentDensity P q x = _
    rw [indicator_of_mem hx,rentD_eq,← mul_assoc]
    congr 1; exact div_mul_cancel₀ _ (hs.2 _ hx).1.ne'
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := surf N) (bd_meas N)] with x hx
    change (simplex N).indicator f x * rentBoundaryDensity P q x = _
    rw [indicator_of_mem hx.1]; simp [f,rentBoundaryDensity,flux,W,costField,costVec,mk,
      ← mul_assoc,div_mul_cancel₀ _ (hs.2 _ hx.1).1.ne']

end
end TargetingRent
end

section
open TargetingNoTransfers TargetingGreen TargetingRent MeasureTheory Set
open Filter hiding mk

private lemma bulk_flux {N} [NeZero N] (P : Primitives N) (hP : P.Standing) {q : Pt N}
    (hq : ∀ i, 0 < q i) (i : Fin N) :
    rentMeasure P q (region q i) =
      (∫ θ in region q i, θ i * density P (costVec P q) θ ∂Bulk N) -
      ∫ θ in region q i, θ i * flux P (costVec P q) θ ∂Edge N := by
  have hm := (compact_region hq i).measurableSet
  obtain ⟨hi,hj⟩ := int_rents P hP hq
  have star {μ : Measure (Pt N)} (hμ : μ = Bulk N ∨ μ = Edge N) :
      ∀ᵐ θ ∂μ.restrict (region q i), thetaStar q θ = θ i := by
    apply (ae_restrict_iff' hm).2
    filter_upwards [unique_region_ae hP.1 hq hμ] with θ ⟨j,hj⟩ ht
    have hh : i=j := by by_contra hn; exact hj.2 i hn ht
    rw [hh,star_unique hq hj]
  change ((Bulk N).withDensityᵥ (rentDensity P q) - (Edge N).withDensityᵥ (rentBoundaryDensity P q)) (region q i) = _
  rw [VectorMeasure.sub_apply,withDensityᵥ_apply hi hm,withDensityᵥ_apply hj hm]
  congr 1
  · exact integral_congr_ae ((star (Or.inl rfl)).mono fun θ h => by rw [rentD_eq,h])
  · exact integral_congr_ae ((star (Or.inr rfl)).mono fun θ h => by
      change thetaStar q θ * flux P (costVec P q) θ = _; rw [h])

theorem solution {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∀ U : Pt N → ℝ, InUcal U →
      lagrangian18 P q U =
        sint (rentMeasure P q) (fun θ => U θ / thetaStar q θ) + dot (costVec P q) P.s) ∧
    (∀ i, rentMeasure P q (region q i) = 0) ∧
    sint (rentMeasure P q) (fun θ => Upure q θ / thetaStar q θ) =
      ∑ i, q i * rentMeasure P q (region q i) ∧
    sint (rentMeasure P q) (fun θ => Upure q θ / thetaStar q θ) = 0 := by
  letI : NeZero N := ⟨by have := hP.1; omega⟩
  let c := costVec P q
  have row (i : Fin N) : ∑ j, matJ P q i j * c j = valueA P q i := by
    have hd := (fact_4 P hP q x hx).1
    have h := Matrix.mul_nonsing_inv (matJ P q) hd
    have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M.mulVec (valueA P q)) h
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec] at he
    exact congrFun he i
  have reg (i : Fin N) : rentMeasure P q (region q i) = 0 := by
    rw [bulk_flux P hP hx.1,Bulk,Edge,Measure.restrict_restrict_of_subset (show region q i ⊆ simplex N from fun _ h => h.1),
      Measure.restrict_restrict (compact_region hx.1 i).measurableSet]
    have he := region_cost_identity P hP q hx.1 c i
    change (∫ θ in region q i, θ i*((P.lam θ-∑ j,c j)*P.g θ+
      (dot (W c θ) (P.grad θ)+P.g θ*divH (W c) θ)) ∂volH N) -
      (∫ θ in region q i ∩ relBoundary N, θ i * flux P c θ ∂surf N) = _ at he
    simp_rw [dot_comm (W c _) (P.grad _)] at he
    rw [row,sub_self] at he
    exact he
  have mass {μ : Measure (Pt N)} (hμ : μ = Bulk N ∨ μ = Edge N) (d : Pt N → ℝ) (hi : Integrable d μ) :
      (∫ θ, Upure q θ*d θ ∂μ) = ∑ i, q i*∫ θ in region q i, θ i*d θ ∂μ := by
    let g (i : Fin N) (θ : Pt N) := q i*(θ i*d θ)
    have hh (i : Fin N) : IntegrableOn (g i) (region q i) μ :=
      (hi.integrableOn.continuousOn_mul (by fun_prop : ContinuousOn (fun θ : Pt N => θ i) _) (compact_region hx.1 i)).const_mul _
    have he := sum_regions hx.1 hP.1 hμ (fun θ => Upure q θ*d θ) g hh
      (fun θ i hu => by rw [((mem_region hx.1 i).1 hu.1).2]; dsimp [g]; ring)
    simpa [g,integral_const_mul] using he
  have eqpure : sint (rentMeasure P q) (fun θ => Upure q θ / thetaStar q θ) =
      ∑ i, q i * rentMeasure P q (region q i) := by
    rw [rent_test P hP hx.1 _ (cont_pure q).continuousOn,mass (.inl rfl) _ (dens_int P hP c),
      mass (.inr rfl) _ (flux_int P hP c),← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [bulk_flux P hP hx.1,mul_sub]
  refine ⟨fun U hu => ?_,reg,eqpure,by simp [eqpure,reg]⟩
  have he := green_cost_identity P hP c U hu
  change welfareU P U-dot c (supplyU P U) =
    (∫ θ in simplex N, U θ*((P.lam θ-∑ j,c j)*P.g θ+
      (dot (W c θ) (P.grad θ)+P.g θ*divH (W c) θ)) ∂volH N) -
    (∫ θ in relBoundary N, U θ*flux P c θ ∂surf N) at he
  simp_rw [dot_comm (W c _) (P.grad _)] at he
  rw [rent_test P hP hx.1 U hu.1.1]
  change welfareU P U - dot c (supplyU P U-P.s) = _+dot c P.s
  have dd : dot c (supplyU P U-P.s) = dot c (supplyU P U)-dot c P.s := by
    simp [dot,mul_sub,Finset.sum_sub_distrib]
  rw [dd]; change welfareU P U-(_-_) = (_-_)+_
  change welfareU P U-dot c (supplyU P U) = (∫ θ, U θ*density P c θ ∂Bulk N) - ∫ θ, U θ*flux P c θ ∂Edge N at he
  linarith
end
