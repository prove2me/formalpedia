-- Prove2me | solution 1 for TargetingNoTransfers.utility_reduction16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:45:02.367681+00:00
-- url     : https://prove2.me/submissions/4b0168ca-3750-46a7-9cd9-948d27a7ee6c

import Theorems.hex_e3.hex_e6.Thm_TargetingNoTransfers_corollary_3
import Theorems.hex_94.hex_f9.Thm_TargetingNoTransfers_proposition_6

open TargetingNoTransfers MeasureTheory Set
private lemma compact_simplex (N : ℕ) : IsCompact (simplex N) := by
  have he : simplex N = mk '' stdSimplex ℝ (Fin N) := by
    ext θ
    exact ⟨fun h => ⟨θ.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  exact he ▸ (isCompact_stdSimplex ℝ (Fin N)).image (PiLp.continuous_toLp 2 _)

private lemma simplex_conv {N} : Convex ℝ (simplex N) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i; exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp [PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,hx.2,hy.2,hab]

private lemma best {N} (q θ : Pt N) (i : Fin N) : θ i*q i ≤ Upure q θ :=
  le_ciSup (Finite.bddAbove_range fun j => θ j*q j) i

private lemma realize {N} [Nonempty (Fin N)] (q θ : Pt N) :
    ∃ i, Upure q θ = θ i*q i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => θ k*q k) Finset.univ_nonempty
  exact ⟨i,le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ _)) (best q θ i)⟩

private lemma cont_pure {N} [Nonempty (Fin N)] (q : Pt N) : Continuous (Upure q) := by
  change Continuous (fun θ : Pt N => ⨆ i, θ i*q i)
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ fun i _ => (PiLp.continuous_apply 2 _ i).mul continuous_const

private lemma positive_pure {N} {q θ : Pt N} (hq : ∀ i, 0 < q i) (ht : θ ∈ simplex N) :
    0 < Upure q θ := by
  have h : ∃ i, 0 < θ i := by
    by_contra! hn
    have hz (i) := le_antisymm (hn i) (ht.1 i)
    have := ht.2; simp [hz] at this
  obtain ⟨i,hi⟩ := h
  exact (mul_pos hi (hq i)).trans_le (best q θ i)

private lemma pure_K {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) : InK (Upure q) := by
  refine ⟨(cont_pure q).continuousOn, fun _ ht => (positive_pure hq ht).le, simplex_conv, ?_⟩
  intro θ _ τ _ a b ha hb _
  obtain ⟨i,hi⟩ := realize q (a • θ+b • τ)
  rw [hi]
  change (a*θ i+b*τ i)*q i ≤ a*Upure q θ+b*Upure q τ
  linarith only [mul_le_mul_of_nonneg_left (best q θ i) ha,mul_le_mul_of_nonneg_left (best q τ i) hb]


open Filter hiding mk
open scoped Topology
private lemma prob_law {N : ℕ} (P : Primitives N) (hP : P.Standing) : IsProbabilityMeasure P.G := by
  have h := hP.2.2.1
  have hi : Integrable P.g ((volH N).restrict (simplex N)) := by
    by_contra hn
    have := integral_undef hn
    linarith [h.1]
  constructor
  rw [Primitives.G, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (h.2.1.mono fun _ hx => hx.le), h.1, ENNReal.ofReal_one]

private lemma law_int {N} (P : Primitives N) (hP : P.Standing) (f : Pt N → ℝ) :
    ∫ θ, f θ ∂P.G = ∫ θ in simplex N, f θ * P.g θ ∂volH N := by
  have h := hP.2.2.1
  rw [Primitives.G,integral_withDensity_eq_integral_toReal_smul₀ h.2.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (h.2.1.mono fun θ hh => by simp [ENNReal.toReal_ofReal hh.le,mul_comm])

private lemma vertex {N} (i : Fin N) : basisVec i ∈ simplex N := by
  constructor
  · intro j; simp [basisVec,mk]; split <;> norm_num
  · simp [basisVec,mk]

private lemma pure_impl {N} [Nonempty (Fin N)] {P : Primitives N} {q : Pt N} {x : Pt N → Pt N}
    (hx : IsPureOptionMech P.G P.s q x) :
    IsAllocation x ∧ IsIC x ∧ ∀ θ ∈ simplex N, Upure q θ = dot θ (x θ) := by
  refine ⟨?_,?_,?_⟩
  · intro θ ht k; obtain ⟨j,_,hj⟩ := hx.2.1 θ ht
    rw [hj]; simp [basisVec,mk]; split <;> simp [(hx.1 j).le]
  · intro θ ht τ hτ
    obtain ⟨i,hi,ei⟩ := hx.2.1 θ ht
    obtain ⟨j,_,ej⟩ := hx.2.1 τ hτ
    rw [ei,ej]; simpa [dot,basisVec,mk,mul_ite] using hi j
  · intro θ ht
    obtain ⟨i,hi,ei⟩ := hx.2.1 θ ht
    rw [ei]; simpa [dot,basisVec,mk,mul_ite] using (show Upure q θ = θ i*q i from le_antisymm (ciSup_le hi) (best q θ i))

private lemma gradual {N} {U : Pt N → ℝ} {θ : Pt N} (h : ∃ w, IsIntrinsicGrad U θ w) :
    IsIntrinsicGrad U θ (gradH U θ) := by
  unfold gradH; rw [dif_pos h]; exact h.choose_spec

private lemma xmeas {N} (U : Pt N → ℝ) (hu : ContinuousOn U (simplex N))
    (hg : ∀ᵐ θ ∂(volH N).restrict (simplex N), ∃ w, IsIntrinsicGrad U θ w) (i : Fin N) :
    AEStronglyMeasurable (fun θ => xU U θ i) ((volH N).restrict (simplex N)) := by
  let a (n : ℕ) := 1/((n:ℝ)+1)
  let v (θ : Pt N) := basisVec i-θ
  let p (n : ℕ) (θ : Pt N) := θ+a n • v θ
  have he (n : ℕ) (θ : Pt N) : p n θ = (1-a n) • θ+a n • basisVec i := by
    dsimp [p,v]; module
  have hm (n : ℕ) : MapsTo (p n) (simplex N) (simplex N) := by
    intro θ ht
    rw [he]
    exact simplex_conv ht (vertex i) (by dsimp [a]; apply sub_nonneg.mpr; apply (div_le_iff₀ (by positivity)).2; simp)
      (by dsimp [a]; positivity) (by ring)
  let f (n : ℕ) (θ : Pt N) := U θ+(U (p n θ)-U θ)/a n
  apply aestronglyMeasurable_of_tendsto_ae (f := f) atTop
  · intro n
    apply ContinuousOn.aestronglyMeasurable _ (compact_simplex N).measurableSet
    exact hu.add (((hu.comp (by dsimp [p,v]; fun_prop) (hm n)).sub hu).div_const _)
  · filter_upwards [hg,ae_restrict_mem (μ := volH N) (compact_simplex N).measurableSet] with θ hgθ ht
    have htg : v θ ∈ tangentSpace N := by
      change ∑ k, (basisVec i k - θ k) = 0
      simp [Finset.sum_sub_distrib,(vertex i).2,ht.2]
    have hd := (gradual hgθ).2 _ htg
    have ha : Tendsto a atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Filter.Eventually.of_forall fun n => (show 0 < a n by dsimp [a]; positivity).ne'⟩
    have hl := hd.tendsto_slope.comp ha
    have hdot : dot (gradH U θ) (v θ) = gradH U θ i - dot (gradH U θ) θ := by
      simp [dot,v,basisVec,mk,mul_sub,mul_ite,Finset.sum_sub_distrib]
    have hfin : xU U θ i = U θ + dot (gradH U θ) (v θ) := by
      simp [xU,ones,mk,hdot]; ring
    rw [hfin]
    apply tendsto_const_nhds.add
    simpa [Function.comp_def,slope_fun_def_field,p] using hl

private lemma accounts {N} (P : Primitives N) (hP : P.Standing) (u : Pt N → ℝ) (x : Pt N → Pt N)
    (hx : IsAllocation x) (hi : IsIC x) (he : ∀ θ ∈ simplex N, u θ = dot θ (x θ)) :
    InUcal u ∧ (∀ i, Integrable (fun θ => x θ i) P.G ∧ ∫ θ, x θ i ∂P.G = supplyU P u i) ∧
    objective1 P.G P.lam x = welfareU P u := by
  haveI := prob_law P hP
  have hC := corollary_3 hP.1 u x hx hi he
  obtain ⟨K,hK⟩ := hC.1
  have hn (θ) (ht : θ ∈ simplex N) : 0 ≤ u θ := by
    rw [he θ ht]; exact Finset.sum_nonneg fun j _ => mul_nonneg (ht.1 j) (hx θ ht j)
  have hu := (proposition_6 hP.1 u hn).1 ⟨x,hx,hi,he⟩
  have hg := hC.2.2.2.1.mono fun _ h => h.1
  have hae := hC.2.2.2.2 x hx hi he
  have hac := (withDensity_absolutelyContinuous ((volH N).restrict (simplex N)) (fun θ => ENNReal.ofReal (P.g θ))).ae_le
  have ht : ∀ᵐ θ ∂P.G, θ ∈ simplex N := (ae_restrict_mem (compact_simplex N).measurableSet).filter_mono hac
  refine ⟨⟨⟨hK.continuousOn,hn,hu.1⟩,hu.2⟩,fun i => ⟨?_,?_⟩,?_⟩
  · have hm := (xmeas u hK.continuousOn hg i).congr (hae.mono fun θ h => congrArg (fun v : Pt N => v i) h.symm)
    apply Integrable.of_bound (μ := P.G) (hm.mono_ac (withDensity_absolutelyContinuous _ _)) (u (basisVec i))
    filter_upwards [ht] with θ hθ
    rw [Real.norm_eq_abs,abs_of_nonneg (hx θ hθ i),he _ (vertex i)]
    simpa [dot,basisVec,mk,ite_mul] using hi _ (vertex i) θ hθ
  · rw [law_int P hP]
    exact integral_congr_ae (hae.mono fun θ h => by simp [h])
  · rw [objective1,law_int P hP]
    apply integral_congr_ae
    exact (ae_restrict_mem (μ := volH N) (compact_simplex N).measurableSet).mono fun θ hθ => by simp [he θ hθ]

theorem solution {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    IsOptimal1 P.G P.lam P.s x ↔ Solves16 P q := by
  letI : NeZero N := ⟨by have := hP.1; omega⟩
  obtain ⟨hn,hi,he⟩ := pure_impl hx
  obtain ⟨hu,ha,hw⟩ := accounts P hP _ _ hn hi he
  have hc (i) := (ha i).2.symm.trans (hx.2.2 i).2
  constructor
  · intro ho
    refine ⟨hu,fun i => (hc i).le,?_⟩
    intro v hv hs
    obtain ⟨y,hyn,hyi,hey⟩ := (proposition_6 hP.1 v hv.1.2.1).2 ⟨hv.1.2.2,hv.2⟩
    obtain ⟨_,hy,hw'⟩ := accounts P hP _ _ hyn hyi hey
    rw [← hw,← hw']
    exact ho.2 y ⟨hyn,hyi,fun i => ⟨(hy i).1,(hy i).2.trans_le (hs i)⟩⟩
  · intro ho
    refine ⟨⟨hn,hi,fun i => ⟨(hx.2.2 i).1,(hx.2.2 i).2.le⟩⟩,fun y hy => ?_⟩
    obtain ⟨hv,hy',hw'⟩ := accounts P hP (fun θ => dot θ (y θ)) y hy.1 hy.2.1 (fun _ _ => rfl)
    rw [hw,hw']; exact ho.2.2 _ hv (fun i => (hy' i).2.symm.trans_le (hy.2.2 i).2)
