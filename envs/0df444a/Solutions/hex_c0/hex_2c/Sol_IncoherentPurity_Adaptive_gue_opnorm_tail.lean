-- Prove2me | solution 1 for IncoherentPurity.Adaptive.gue_opnorm_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:56:23.343596+00:00
-- url     : https://prove2.me/submissions/ff8b0d5e-e6ec-4213-a8a4-e1071c481258

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

open Metric in
theorem aux_gue_sep_card {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {δ : ℝ} (hδ : 0 < δ) (C : Finset E)
    (hC : ∀ x ∈ C, ‖x‖ ≤ 1) (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ ≤ dist x y) :
    (C.card : ℝ) ≤ (1 + 2 / δ) ^ Module.finrank ℝ E := by
  borelize E
  set μ : Measure E := Measure.addHaar
  set n := Module.finrank ℝ E
  have hdisj : (C : Set E).PairwiseDisjoint (fun x => ball x (δ / 2)) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hz1 hz2 => ?_
    have := hsep x hx y hy hxy
    rw [mem_ball] at hz1 hz2
    have := dist_triangle_left x y z
    linarith
  have hsub : (⋃ x ∈ C, ball x (δ / 2)) ⊆ ball (0 : E) (1 + δ / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [mem_ball] at hz ⊢
    have := hC x hx
    rw [dist_zero_right]
    have := dist_triangle z x 0
    rw [dist_zero_right] at this
    rw [dist_zero_right] at this
    linarith
  have h1 := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)] at h1
  simp only [Measure.addHaar_ball μ _ (by positivity : (0:ℝ) ≤ δ / 2),
    Measure.addHaar_ball μ _ (by positivity : (0:ℝ) ≤ 1 + δ / 2), Finset.sum_const,
    nsmul_eq_mul] at h1
  have hpos : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hfin : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at h1
  have h2 := (ENNReal.mul_le_mul_iff_left hpos hfin).1 h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : (1 + 2 / δ) ^ n * (δ / 2) ^ n = (1 + δ / 2) ^ n := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have h4 : 0 < (δ / 2) ^ n := by positivity
  nlinarith

open Metric in
theorem aux_gue_net (d : ℕ) (hd : 0 < d) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin d)), (N.card : ℝ) ≤ 81 ^ d ∧ (∀ u ∈ N, ‖u‖ ≤ 1) ∧
      ∀ x : EuclideanSpace ℂ (Fin d), ‖x‖ ≤ 1 → ∃ u ∈ N, ‖x - u‖ ≤ 1 / 4 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set E := EuclideanSpace ℂ (Fin d)
  have hn : Module.finrank ℝ E = 2 * d := by
    rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin]
  set A : Set E := closedBall 0 1
  set ε : NNReal := 1 / 4
  have hK : ∀ C : Set E, C ⊆ A → IsSeparated (ε : ℝ≥0∞) C → C.encard ≤ ((81 ^ d : ℕ) : ℕ∞) := by
    intro C hCA hCs
    by_contra hlt
    push Not at hlt
    obtain ⟨t, htC, htcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htfin : t.Finite := Set.finite_of_encard_eq_coe (k := 81 ^ d + 1) (by rw [htcard]; norm_cast)
    have hcard : htfin.toFinset.card = 81 ^ d + 1 := by
      have := htfin.encard_eq_coe_toFinset_card
      rw [htcard] at this
      exact_mod_cast this.symm
    have := aux_gue_sep_card (E := E) (δ := 1/4) (by norm_num) htfin.toFinset
      (fun x hx => by
        have := hCA (htC (htfin.mem_toFinset.1 hx))
        simpa [A] using this)
      (fun x hx y hy hxy => by
        have h : (ε : ℝ≥0∞) < edist x y :=
          hCs (htC (htfin.mem_toFinset.1 hx)) (htC (htfin.mem_toFinset.1 hy)) hxy
        rw [edist_dist] at h
        have h' : ((1/4 : NNReal) : ℝ≥0∞) = ENNReal.ofReal (1/4) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
        simp only [ε] at h
        rw [h', ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)] at h
        exact h.le)
    rw [hcard, hn] at this
    norm_num at this
    rw [pow_mul] at this
    norm_num at this
  have hpack : packingNumber ε A ≤ ((81 ^ d : ℕ) : ℕ∞) := by
    unfold packingNumber
    exact iSup₂_le fun C hC => iSup_le fun hs => hK C hC hs
  have hne : packingNumber ε A ≠ ⊤ := ne_top_of_le_ne_top (by simp) hpack
  set N := maximalSeparatedSet ε A
  have hNcard : N.encard ≤ ((81 ^ d : ℕ) : ℕ∞) := by
    rw [encard_maximalSeparatedSet hne]; exact hpack
  have hNfin : N.Finite := Set.finite_of_encard_le_coe hNcard
  refine ⟨hNfin.toFinset, ?_, ?_, ?_⟩
  · have := hNfin.encard_eq_coe_toFinset_card
    rw [this] at hNcard
    exact_mod_cast hNcard
  · intro u hu
    have := maximalSeparatedSet_subset (hNfin.mem_toFinset.1 hu)
    simpa [A] using this
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hne (by simpa [A] using hx)
    refine ⟨y, hNfin.mem_toFinset.2 hy, ?_⟩
    have hxy' : edist x y ≤ ε := hxy
    rw [edist_dist, ← dist_eq_norm] at *
    have h' : ((1/4 : NNReal) : ℝ≥0∞) = ENNReal.ofReal (1/4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    simp only [ε, h'] at hxy'
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hxy'

theorem aux_gue_norm_le_net {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (hT : (T : E →ₗ[ℂ] E).IsSymmetric) (N : Finset E)
    (hN1 : ∀ u ∈ N, ‖u‖ ≤ 1) (hcov : ∀ x : E, ‖x‖ ≤ 1 → ∃ u ∈ N, ‖x - u‖ ≤ 1 / 4)
    (t : ℝ) (ht : 0 ≤ t) (hq : ∀ u ∈ N, |(inner ℂ (T u) u).re| ≤ t) : ‖T‖ ≤ 2 * t := by
  have key : ∀ x, |T.rayleighQuotient x| ≤ t + ‖T‖ / 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]; positivity
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    set w : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hw : ‖w‖ = 1 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      field_simp
    rw [← T.rayleigh_smul x (c := ((‖x‖⁻¹ : ℝ) : ℂ)) (by simp [hxn])]
    change |T.reApplyInnerSelf w / ‖w‖ ^ 2| ≤ _
    rw [hw, one_pow, div_one, ContinuousLinearMap.reApplyInnerSelf_apply]
    obtain ⟨u, hu, hwu⟩ := hcov w hw.le
    have hu1 := hN1 u hu
    have hsplit : inner ℂ (T w) w - inner ℂ (T u) u =
        inner ℂ (T w) (w - u) + inner ℂ (T (w - u)) u := by
      rw [inner_sub_right, map_sub, inner_sub_left]; ring
    have h1 : ‖inner ℂ (T w) (w - u)‖ ≤ ‖T‖ / 4 := by
      calc ‖inner ℂ (T w) (w - u)‖ ≤ ‖T w‖ * ‖w - u‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖w‖) * (1 / 4) := by
          gcongr; exact T.le_opNorm w
        _ = ‖T‖ / 4 := by rw [hw]; ring
    have h2 : ‖inner ℂ (T (w - u)) u‖ ≤ ‖T‖ / 4 := by
      calc ‖inner ℂ (T (w - u)) u‖ ≤ ‖T (w - u)‖ * ‖u‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖w - u‖) * 1 := by
          gcongr; exact T.le_opNorm _
        _ ≤ (‖T‖ * (1 / 4)) * 1 := by gcongr
        _ = ‖T‖ / 4 := by ring
    have h3 : |(inner ℂ (T w) w).re - (inner ℂ (T u) u).re| ≤ ‖T‖ / 2 := by
      rw [← Complex.sub_re, hsplit]
      calc |(inner ℂ (T w) (w - u) + inner ℂ (T (w - u)) u).re|
          ≤ ‖inner ℂ (T w) (w - u) + inner ℂ (T (w - u)) u‖ := Complex.abs_re_le_norm _
        _ ≤ ‖inner ℂ (T w) (w - u)‖ + ‖inner ℂ (T (w - u)) u‖ := norm_add_le _ _
        _ ≤ ‖T‖ / 2 := by linarith
    have h4 := hq u hu
    have := abs_sub_abs_le_abs_sub (inner ℂ (T w) w).re (inner ℂ (T u) u).re
    change |(inner ℂ (T w) w).re| ≤ _
    linarith
  have : ⨆ x, |T.rayleighQuotient x| ≤ t + ‖T‖ / 2 := ciSup_le key
  rw [← T.norm_eq_iSup_rayleighQuotient hT] at this
  linarith

/-- quadratic form `re ⟪A u, u⟫`. -/
def aux_gue_q {d : ℕ} (A : Op d) (u : EuclideanSpace ℂ (Fin d)) : ℝ :=
  (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) A u) u).re

theorem aux_gue_q_inner {d : ℕ} (A : Op d) (u : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) A u) u =
      ∑ i, ∑ j, star (A i j) * (u i * star (u j)) := by
  rw [PiLp.inner_apply]
  simp only [ofLp_toEuclideanCLM, RCLike.inner_apply, mulVec, dotProduct, map_sum, map_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.star_def]
  ring

theorem aux_gue_q_perturbation {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d))
    (u : EuclideanSpace ℂ (Fin d)) :
    aux_gue_q (perturbation E θ) u = ∑ r, θ r * aux_gue_q (E.basis r) u := by
  simp only [aux_gue_q, aux_gue_q_inner, perturbation]
  simp only [Matrix.sum_apply, Matrix.smul_apply, star_sum, Finset.sum_mul, Complex.re_sum,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc,
    Complex.re_ofReal_mul]

theorem aux_gue_bessel {d : ℕ} (E : Encoding d) (u : EuclideanSpace ℂ (Fin d)) :
    ∑ r, (aux_gue_q (E.basis r) u) ^ 2 ≤ ‖u‖ ^ 4 := by
  classical
  let w : Fin (gaussDim d) → EuclideanSpace ℂ (Fin d × Fin d) :=
    fun r => WithLp.toLp 2 (fun p => E.basis r p.1 p.2)
  let x : EuclideanSpace ℂ (Fin d × Fin d) := WithLp.toLp 2 (fun p => u p.1 * star (u p.2))
  have hwx : ∀ r, inner ℂ (w r) x = inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (E.basis r) u) u := by
    intro r
    rw [aux_gue_q_inner, PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [w, x, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.star_def]
    ring
  have hww : ∀ r s, inner ℂ (w r) (w s) = ((E.basis r * E.basis s).trace) := by
    intro r s
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace, Finset.sum_comm]
    simp only [w, RCLike.inner_apply, diag_apply, mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun (E.hermitian r) j) i
    rw [conjTranspose_apply] at this
    rw [← this]; simp [mul_comm]
  have hon : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro r s
    have hreal : (inner ℂ (w r) (w s)).im = 0 := by
      have h1 := inner_conj_symm (𝕜 := ℂ) (w r) (w s)
      rw [hww, hww, Matrix.trace_mul_comm] at h1
      rw [hww]
      have := congrArg Complex.im h1
      simp at this
      linarith
    apply Complex.ext
    · rw [hww, E.orthonormal r s]; split_ifs <;> simp
    · rw [hreal]; split_ifs <;> simp
  have hb := hon.sum_inner_products_le x (s := Finset.univ)
  have hx : ‖x‖ ^ 2 = ‖u‖ ^ 4 := by
    rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    simp only [x, norm_mul, norm_star, mul_pow]
  calc ∑ r, (aux_gue_q (E.basis r) u) ^ 2 ≤ ∑ r, ‖inner ℂ (w r) x‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [hwx, aux_gue_q, ← sq_abs]
        gcongr
        exact Complex.abs_re_le_norm _
    _ ≤ ‖x‖ ^ 2 := hb
    _ = ‖u‖ ^ 4 := hx

theorem aux_gue_subG_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c c' : NNReal} (h : HasSubgaussianMGF X c μ) (hc : c ≤ c') : HasSubgaussianMGF X c' μ where
  integrable_exp_mul t := h.integrable_exp_mul t
  mgf_le t := by
    refine (h.mgf_le t).trans (Real.exp_le_exp.2 ?_)
    have : (c : ℝ) ≤ c' := hc
    have := sq_nonneg t
    gcongr

theorem aux_gue_tail {D : ℕ} (v : ℝ) (hv : 0 < v) (c : Fin D → ℝ) (hc : ∑ r, c r ^ 2 ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    gaussianPrior D v {θ | t < |∑ r, c r * θ r|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * v))) := by
  set σ : NNReal := Real.toNNReal v
  have hσ : (σ : ℝ) = v := Real.coe_toNNReal v hv.le
  set μ : Fin D → Measure ℝ := fun _ => gaussianReal 0 σ
  have hG : HasSubgaussianMGF id σ (gaussianReal 0 σ) :=
    ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by rw [mgf_id_gaussianReal]; simp⟩
  have hr' : ∀ r, ∃ k : NNReal, (k : ℝ) = c r ^ 2 ∧ HasSubgaussianMGF (fun θ : Fin D → ℝ => c r * θ r)
      (k * σ) (Measure.pi μ) := by
    intro r
    refine ⟨Real.toNNReal (c r ^ 2), Real.coe_toNNReal _ (sq_nonneg _), ?_⟩
    have h1 := hG.const_mul (c r)
    have h2 : (Measure.pi μ).map (Function.eval r) = gaussianReal 0 σ :=
      (measurePreserving_eval μ r).map_eq
    rw [← h2] at h1
    have e : Real.toNNReal (c r ^ 2) * σ = ⟨c r ^ 2, sq_nonneg (c r)⟩ * σ := by
      congr 1; ext; simp [sq_nonneg]; rfl
    rw [e]
    exact h1.of_map (measurable_pi_apply r).aemeasurable
  choose k hk hr using hr'
  have hind : iIndepFun (fun r (θ : Fin D → ℝ) => c r * θ r) (Measure.pi μ) :=
    iIndepFun_pi (X := fun r (x : ℝ) => c r * x) (fun r => by fun_prop)
  have hS := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) (fun r _ => hr r)
  have hle : (∑ r ∈ Finset.univ, k r * σ) ≤ σ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [NNReal.coe_mul, hk]
    rw [← Finset.sum_mul]
    have : (0:ℝ) ≤ σ := σ.2
    nlinarith
  have hS' := aux_gue_subG_mono hS hle
  have hN := hS'.neg
  have hP : IsProbabilityMeasure (Measure.pi μ) := inferInstance
  have h1 := hS'.measure_ge_le ht
  have h2 := hN.measure_ge_le ht
  rw [hσ] at h1 h2
  have hsub : {θ : Fin D → ℝ | t < |∑ r, c r * θ r|} ⊆
      {θ | t ≤ ∑ r ∈ Finset.univ, c r * θ r} ∪ {θ | t ≤ (-fun θ => ∑ r ∈ Finset.univ, c r * θ r) θ} := by
    intro θ hθ
    simp only [Set.mem_ofPred_eq] at hθ
    rcases le_or_gt 0 (∑ r, c r * θ r) with h | h
    · left; simp only [Set.mem_ofPred_eq]; rw [abs_of_nonneg h] at hθ; linarith
    · right; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; rw [abs_of_neg h] at hθ; linarith
  unfold gaussianPrior
  calc Measure.pi μ {θ | t < |∑ r, c r * θ r|}
      ≤ Measure.pi μ {θ | t ≤ ∑ r ∈ Finset.univ, c r * θ r} +
        Measure.pi μ {θ | t ≤ (-fun θ => ∑ r ∈ Finset.univ, c r * θ r) θ} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * v))) + ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * v))) := by
        gcongr
        · rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal h1
        · rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * v))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf


/-- `2·81^d·e^{-8d} ≤ e^{-d}` for `d ≥ 1`. -/
theorem aux_gue_arith (d : ℕ) (hd : 0 < d) (n : ℕ) (hn : (n : ℝ) ≤ 81 ^ d) :
    (n : ℝ) * (2 * Real.exp (-8 * (d : ℝ))) ≤ Real.exp (-(d : ℝ)) := by
  have h7 : (162 : ℝ) ≤ Real.exp 7 := by
    have h1 := Real.exp_one_gt_d9
    have : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (162 : ℝ) ≤ 2.7182818283 ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := by gcongr
  have hbase : 162 * Real.exp (-8) ≤ Real.exp (-1) := by
    have : Real.exp (-8) = Real.exp (-1) * Real.exp (-7) := by rw [← Real.exp_add]; norm_num
    rw [this, Real.exp_neg 7]
    have h0 : 0 < Real.exp (-1) := Real.exp_pos _
    have h7' : 0 < Real.exp 7 := Real.exp_pos _
    rw [show 162 * (Real.exp (-1) * (Real.exp 7)⁻¹) = Real.exp (-1) * (162 / Real.exp 7) by ring]
    have : 162 / Real.exp 7 ≤ 1 := by rw [div_le_one h7']; exact h7
    nlinarith
  have e1 : Real.exp (-8 * (d : ℝ)) = Real.exp (-8) ^ d := by
    rw [← Real.exp_nat_mul]; ring_nf
  have e2 : Real.exp (-(d : ℝ)) = Real.exp (-1) ^ d := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e1, e2]
  have h2 : (2 : ℝ) ≤ 2 ^ d := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    simpa using this
  have hp : 0 ≤ Real.exp (-8) ^ d := by positivity
  calc (n : ℝ) * (2 * Real.exp (-8) ^ d) ≤ 81 ^ d * (2 ^ d * Real.exp (-8) ^ d) := by
        gcongr
    _ = (162 * Real.exp (-8)) ^ d := by
        rw [mul_pow, show (162 : ℝ) = 81 * 2 by norm_num, mul_pow]; ring
    _ ≤ Real.exp (-1) ^ d := by gcongr

theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ (E : Encoding d) (v : ℝ), 0 < v →
  gaussianPrior (gaussDim d) v {θ | C * Real.sqrt ((d : ℝ) * v) < opNorm (perturbation E θ)} ≤
    ENNReal.ofReal (Real.exp (-(d : ℝ))) := by
  refine ⟨8, by norm_num, fun d hd E v hv => ?_⟩
  obtain ⟨N, hNcard, hN1, hcov⟩ := aux_gue_net d hd
  set t : ℝ := 4 * Real.sqrt ((d : ℝ) * v) with ht
  have ht0 : 0 ≤ t := by positivity
  set c : EuclideanSpace ℂ (Fin d) → Fin (gaussDim d) → ℝ :=
    fun u r => aux_gue_q (E.basis r) u with hc
  have hsub : {θ | 8 * Real.sqrt ((d : ℝ) * v) < opNorm (perturbation E θ)} ⊆
      ⋃ u ∈ N, {θ : Vec (gaussDim d) | t < |∑ r, c u r * θ r|} := by
    intro θ hθ
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
    have hH : (perturbation E θ).IsHermitian := by
      unfold perturbation Matrix.IsHermitian
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.conjTranspose_smul, (E.hermitian r).eq, star_trivial]
    have hT : ((Matrix.toEuclideanCLM (𝕜 := ℂ) (perturbation E θ) :
        EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))).IsSymmetric := by
      rw [coe_toEuclideanCLM_eq_toEuclideanLin]; exact isSymmetric_toEuclideanLin_iff.2 hH
    have h2 := aux_gue_norm_le_net _ hT N hN1 hcov t ht0 (fun u hu => by
      have h := hcon u hu
      change |aux_gue_q (perturbation E θ) u| ≤ t
      rw [aux_gue_q_perturbation]
      simpa [c, mul_comm] using h)
    have h3 : opNorm (perturbation E θ) ≤ 8 * Real.sqrt ((d : ℝ) * v) := by
      unfold opNorm
      calc _ ≤ 2 * t := h2
        _ = 8 * Real.sqrt ((d : ℝ) * v) := by rw [ht]; ring
    simp only [Set.mem_ofPred_eq] at hθ
    linarith
  have hcb : ∀ u ∈ N, ∑ r, c u r ^ 2 ≤ 1 := by
    intro u hu
    have h1 := aux_gue_bessel E u
    have h2 := hN1 u hu
    have : ‖u‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
    exact h1.trans this
  have hexp : -t ^ 2 / (2 * v) = -8 * (d : ℝ) := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp; ring
  calc (gaussianPrior (gaussDim d) v)
        {θ | 8 * Real.sqrt ((d : ℝ) * v) < opNorm (perturbation E θ)}
      ≤ (gaussianPrior (gaussDim d) v)
          (⋃ u ∈ N, {θ : Vec (gaussDim d) | t < |∑ r, c u r * θ r|}) :=
        measure_mono hsub
    _ ≤ ∑ u ∈ N, (gaussianPrior (gaussDim d) v)
          {θ : Vec (gaussDim d) | t < |∑ r, c u r * θ r|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ u ∈ N, ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * v))) :=
        Finset.sum_le_sum fun u hu => aux_gue_tail v hv (c u) (hcb u hu) t ht0
    _ = ENNReal.ofReal ((N.card : ℝ) * (2 * Real.exp (-t ^ 2 / (2 * v)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (Real.exp (-(d : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hexp]
        exact aux_gue_arith d hd N.card hNcard
