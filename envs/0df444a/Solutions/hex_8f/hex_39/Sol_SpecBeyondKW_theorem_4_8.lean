-- Prove2me | solution 1 for SpecBeyondKW.theorem_4_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:02:26.973747+00:00
-- url     : https://prove2.me/submissions/1185d498-9389-45fc-9a14-33841afa12c0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Theorems.hex_4d.hex_ba.Thm_SpecBeyondKW_proposition_4_7
import Theorems.hex_31.hex_da.Thm_HKOT23_BHH_local_haar_moments

noncomputable section

open Matrix MeasureTheory Equiv ProbabilityTheory Set Metric Module RCLike InnerProductSpace
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace SpecBeyondKW

private lemma quarterSeparated_card {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset E) (hs : ∀ x ∈ s, ‖x‖ ≤ 1)
    (hsep : (s : Set E).Pairwise (fun x y => 1 / 4 ≤ dist x y)) :
    s.card ≤ 9 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1 / 8
  let R : ℝ := 9 / 8
  have hδ : 0 < δ := by norm_num [δ]
  have hR : 0 < R := by norm_num [R]
  have hd : (s : Set E).PairwiseDisjoint (fun x => ball x δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    have h := hsep hx hy hxy
    norm_num [δ] at h ⊢
    exact h
  have hcontain : (⋃ x ∈ s, ball x δ) ⊆ ball (0 : E) R := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    change δ + ‖x‖ ≤ R
    calc
      δ + ‖x‖ ≤ δ + 1 := add_le_add_right (hs x hx) _
      _ = R := by norm_num [δ, R]
  have h : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal (R ^ finrank ℝ E) * μ (ball 0 1) := by
    calc
      _ = μ (⋃ x ∈ s, ball x δ) := by
        rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) R) := measure_mono hcontain
      _ = _ := μ.addHaar_ball_of_pos _ hR
  have h' := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne).mp h
  have hr : (s.card : ℝ) * δ ^ finrank ℝ E ≤ R ^ finrank ℝ E := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] using
      ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) h'
  have hc := (le_div_iff₀ (pow_pos hδ _)).mpr hr
  rw [← div_pow, show R / δ = 9 by norm_num [R, δ]] at hc
  exact_mod_cast hc

private lemma sphere_quarter_net {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ s : Finset E, s.card ≤ 9 ^ finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1 / 4 := by
  classical
  let A := Metric.sphere (0 : E) 1
  let ε : ℝ≥0 := 1 / 4
  have hε : 2 * (ε / 2) = ε := by ring
  obtain ⟨C, _, hCf, hC⟩ := exists_finite_isCover_of_totallyBounded
    (ε := ε / 2) (by norm_num [ε]) (isCompact_sphere (0 : E) 1).totallyBounded
  have hP : packingNumber ε A ≠ ⊤ := by
    rw [← hε]
    exact ((packingNumber_two_mul_le_externalCoveringNumber _ _).trans_lt
      (hC.externalCoveringNumber_le_encard.trans_lt hCf.encard_lt_top)).ne
  let N := maximalSeparatedSet ε A
  have hN : N.Finite := Set.encard_ne_top_iff.mp ((encard_maximalSeparatedSet hP).trans_ne hP)
  have hNs : N ⊆ A := maximalSeparatedSet_subset
  have hNunit : ∀ x ∈ hN.toFinset, ‖x‖ = 1 := by
    intro x hx
    simpa [A, Metric.mem_sphere, dist_zero_right] using hNs (hN.mem_toFinset.mp hx)
  have hNsep : Metric.IsSeparated ε N := isSeparated_maximalSeparatedSet
  refine ⟨hN.toFinset, quarterSeparated_card _ (fun x hx => (hNunit x hx).le) ?_, hNunit, ?_⟩
  · intro x hx y hy hxy
    have hh := hNsep (hN.mem_toFinset.mp hx) (hN.mem_toFinset.mp hy) hxy
    change (ε : ℝ≥0∞) < edist x y at hh
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.coe_nonneg] at hh
    exact hh.le
  · intro x hx
    have hxA : x ∈ A := by simpa [A, Metric.mem_sphere, dist_zero_right] using hx
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hP hxA
    refine ⟨y, hN.mem_toFinset.mpr hy, ?_⟩
    change edist x y ≤ (ε : ℝ≥0∞) at hxy
    rw [← ENNReal.ofReal_coe_nnreal, edist_le_ofReal ε.coe_nonneg] at hxy
    exact hxy

private lemma symmetric_norm_le_of_net {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (T : E →L[𝕜] E) (hT : T.IsSymmetric) (N : Finset E)
    (hN : ∀ y ∈ N, ‖y‖ = 1)
    (hcover : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, dist x y ≤ 1 / 4)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ y ∈ N, |T.reApplyInnerSelf y| ≤ b) : ‖T‖ ≤ 2 * b := by
  have hbil (u v : E) : |re (inner 𝕜 (T u) v)| ≤ ‖T‖ * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖inner 𝕜 (T u) v‖ := abs_re_le_norm _
      _ ≤ ‖T u‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg _)
  have hu (x : E) (hx : ‖x‖ = 1) : |T.reApplyInnerSelf x| ≤ b + ‖T‖ / 2 := by
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    rw [dist_eq_norm] at hxy
    have hdiff : T.reApplyInnerSelf x - T.reApplyInnerSelf y =
        re (inner 𝕜 (T (x - y)) x) + re (inner 𝕜 (T y) (x - y)) := by
      simp only [ContinuousLinearMap.reApplyInnerSelf_apply, map_sub, inner_sub_left,
        inner_sub_right, map_sub]
      ring
    have H1 := hbil (x - y) x
    have H2 := hbil y (x - y)
    rw [hx, mul_one] at H1
    rw [hN y hy, mul_one] at H2
    have hsmall := mul_le_mul_of_nonneg_left hxy (norm_nonneg T)
    calc
      _ = |T.reApplyInnerSelf y + (T.reApplyInnerSelf x - T.reApplyInnerSelf y)| := by ring_nf
      _ ≤ |T.reApplyInnerSelf y| + |T.reApplyInnerSelf x - T.reApplyInnerSelf y| := abs_add_le ..
      _ ≤ b + (|re (inner 𝕜 (T (x - y)) x)| + |re (inner 𝕜 (T y) (x - y))|) := by
        rw [hdiff]
        exact add_le_add (hbound y hy) (abs_add_le ..)
      _ ≤ b + ‖T‖ / 2 := by linarith only [H1, H2, hsmall]
  have hall (x : E) : |T.rayleighQuotient x| ≤ b + ‖T‖ / 2 := by
    by_cases hx : x = 0
    · rw [hx, T.rayleighQuotient_apply_zero, abs_zero]
      positivity
    let c : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
    have hc : c ≠ 0 := by simp [c, hx]
    have hx' : ‖c • x‖ = 1 := by
      rw [norm_smul, show ‖c‖ = ‖x‖⁻¹ by simp [c],
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hunit := hu (c • x) hx'
    rwa [← T.rayleigh_smul x hc, ContinuousLinearMap.rayleighQuotient, hx', one_pow, div_one]
  have hnorm : ‖T‖ ≤ b + ‖T‖ / 2 := by
    exact (T.norm_eq_iSup_rayleighQuotient hT).trans_le (ciSup_le hall)
  linarith only [hnorm]

private lemma subgamma_cardinal_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {n d : ℝ} (hn : 0 < n) (hd : 0 ≤ d)
    (h : IsSubGamma μ X (36 * d / n ^ 2) (2 / n)) :
    μ {p | 216 * d / n ≤ |X p - ∫ q, X q ∂μ|} ≤ ENNReal.ofReal (2 * Real.exp (-50 * d)) := by
  have := h.1
  let Y : Ω → ℝ := fun p => X p - ∫ q, X q ∂μ
  let δ := 216 * d / n
  let t := n / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : 2 / n * t = 1 / 2 := by dsimp [t]; field_simp; ring
  have hplus := h.2.2 t (by rw [abs_of_pos ht, hsmall]; norm_num)
  have hminus := h.2.2 (-t) (by rw [abs_neg, abs_of_pos ht, hsmall]; norm_num)
  have harg : -t * δ + (36 * d / n ^ 2) * t ^ 2 / (2 * (1 - 2 / n * t)) ≤ -50 * d := by
    rw [hsmall]
    have he : -t * δ + (36 * d / n ^ 2) * t ^ 2 / (2 * (1 - 1 / 2)) =
        -(207 / 4) * d := by
      dsimp [t, δ]
      field_simp
      ring
    rw [he]
    linarith only [hd]
  have hup : μ {p | δ ≤ Y p} ≤ ENNReal.ofReal (Real.exp (-50 * d)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (-t * δ) * mgf Y μ t := measure_ge_le_exp_mul_mgf δ ht.le hplus.1
      _ ≤ Real.exp (-t * δ) * Real.exp ((36 * d / n ^ 2) * t ^ 2 / (2 * (1 - 2 / n * t))) := by
        exact mul_le_mul_of_nonneg_left (by simpa only [mgf, abs_of_pos ht] using hplus.2)
          (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr harg
  have hdown : μ {p | Y p ≤ -δ} ≤ ENNReal.ofReal (Real.exp (-50 * d)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (-(-t) * (-δ)) * mgf Y μ (-t) := measure_le_le_exp_mul_mgf (-δ) (neg_nonpos.mpr ht.le) hminus.1
      _ ≤ Real.exp (-t * δ) * Real.exp ((36 * d / n ^ 2) * t ^ 2 / (2 * (1 - 2 / n * t))) := by
        rw [neg_neg, mul_neg, ← neg_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [mgf, abs_neg, abs_of_pos ht, neg_sq] using hminus.2)
          (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr harg
  have heq : {p | 216 * d / n ≤ |Y p|} = {p | Y p ≤ -δ} ∪ {p | δ ≤ Y p} := by
    ext p
    change 216 * d / n ≤ |Y p| ↔ Y p ≤ -δ ∨ δ ≤ Y p
    rw [le_abs, le_neg, or_comm]
  change μ {p | 216 * d / n ≤ |Y p|} ≤ _
  rw [heq]
  calc
    _ ≤ μ {p | Y p ≤ -δ} + μ {p | δ ≤ Y p} := measure_union_le _ _
    _ ≤ _ := by rw [two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]; exact add_le_add hdown hup

private lemma concentration_budget (d : ℕ) (hd : 0 < d) :
    (9 : ℝ) ^ (2 * d) * (2 * Real.exp (-50 * (d : ℝ))) ≤ 0.01 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    convert Real.add_one_le_exp 1 using 1
    norm_num
  have hpow : (9 : ℝ) ^ (2 * d) ≤ Real.exp (10 * (d : ℝ)) := by
    rw [pow_mul, show (9 : ℝ)^2 = 81 by norm_num, mul_comm, Real.exp_nat_mul]
    gcongr
    calc
      (81 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (200 : ℝ) ≤ Real.exp 40 := by
    calc
      (200 : ℝ) ≤ (2 : ℝ)^40 := by norm_num
      _ ≤ (Real.exp 1)^40 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ Real.exp (10 * (d : ℝ)) * (2 * Real.exp (-50 * (d : ℝ))) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2 * Real.exp (-40 * (d : ℝ)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 2 * Real.exp (-40) := by
      gcongr
      linarith only [hd']
    _ ≤ 0.01 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith only [h₂]

private lemma symmetric_op_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    (T : Ω → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (hT : ∀ p, (T p).IsSymmetric)
    (hMeas : ∀ y, Measurable fun p => (T p).reApplyInnerSelf y)
    (hTail : ∀ y, ‖y‖ = 1 →
      μ {p | 216 * (d : ℝ) / n ≤ |(T p).reApplyInnerSelf y|} ≤
        ENNReal.ofReal (2 * Real.exp (-50 * (d : ℝ)))) :
    ENNReal.ofReal 0.99 ≤ μ {p | ‖T p‖ ≤ 432 * (d : ℝ) / n} := by
  classical
  let E := EuclideanSpace ℂ (Fin d)
  obtain ⟨N, hcard, hN, hcover⟩ := sphere_quarter_net (E := E)
  have hdim : finrank ℝ E = 2 * d := by
    rw [finrank_real_of_complex]
    simp [E, finrank_euclideanSpace]
  rw [hdim] at hcard
  let B : E → Set Ω := fun y => {p | 216 * (d : ℝ) / n ≤ |(T p).reApplyInnerSelf y|}
  let bad := ⋃ y ∈ N, B y
  have hbad : MeasurableSet bad := Finset.measurableSet_biUnion N fun y _ =>
    measurableSet_le measurable_const (hMeas y).abs
  have hcap : μ bad ≤ ENNReal.ofReal 0.01 := by
    calc
      _ ≤ ∑ y ∈ N, μ (B y) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _y ∈ N, ENNReal.ofReal (2 * Real.exp (-50 * (d : ℝ))) :=
        Finset.sum_le_sum fun y hy => hTail y (hN y hy)
      _ = ENNReal.ofReal ((N.card : ℝ) * (2 * Real.exp (-50 * (d : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
      _ ≤ ENNReal.ofReal 0.01 := ENNReal.ofReal_le_ofReal <|
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans
          (concentration_budget d hd)
  have hgood : badᶜ ⊆ {p | ‖T p‖ ≤ 432 * (d : ℝ) / n} := by
    intro p hp
    have hb : 0 ≤ 216 * (d : ℝ) / n := by positivity
    have hNbound (y : E) (hy : y ∈ N) : |(T p).reApplyInnerSelf y| ≤ 216 * (d : ℝ) / n := by
      exact le_of_not_ge fun H => hp (mem_iUnion₂.mpr ⟨y, hy, H⟩)
    change ‖T p‖ ≤ _
    have hh := symmetric_norm_le_of_net (T p) (hT p) N hN hcover _ hb hNbound
    exact hh.trans_eq (by ring)
  calc
    _ = 1 - ENNReal.ofReal 0.01 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 0.01)]
      norm_num
    _ ≤ 1 - μ bad := tsub_le_tsub_left hcap _
    _ = μ badᶜ := (prob_compl_eq_one_sub hbad).symm
    _ ≤ _ := measure_mono hgood


open MixedCloning.Optimal Unitary

private theorem mixEst_isHermitian {d r : ℕ} (n : ℕ) (v : Fin d × Fin r → ℂ) :
    (mixEst n v).IsHermitian := by
  have hp : (pure v).IsHermitian := IsHermitian.ext fun i j => by
    simp [MixedCloning.Optimal.pure, mul_comm]
  have hGPS : (gpsEst n v).IsHermitian := by
    unfold gpsEst
    exact (hp.smul (by simp [IsSelfAdjoint])).sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  refine IsHermitian.ext fun i j => ?_
  change star (∑ z : Fin r, gpsEst n v (j, z) (i, z)) = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun z _ => hGPS.apply (i, z) (j, z)

private def invSylvester {d : ℕ} (R : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ := fun i j => ((2 / (R i + R j) : ℝ) : ℂ) * M i j

private theorem invSylvester_isHermitian {d : ℕ} (R : Fin d → ℝ)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) : (invSylvester R M).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  change star (((2 / (R j + R i) : ℝ) : ℂ) * M j i) = ((2 / (R i + R j) : ℝ) : ℂ) * M i j
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hM.apply i j, add_comm (R j), mul_comm]

private theorem sylvester_inv {d : ℕ} (R : Fin d → ℝ) (hR : ∀ i, 0 < R i)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    M = (1 / 2 : ℂ) • (diagonal (fun i => (R i : ℂ)) * invSylvester R M +
      invSylvester R M * diagonal (fun i => (R i : ℂ))) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul,
    invSylvester, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add]
  have h : (R i : ℂ) + (R j : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos (hR i) (hR j)).ne'
  field_simp

private theorem unitVec_iff_euclidean_norm {d : ℕ} (w : Fin d → ℂ) :
    IsUnitVec w ↔ ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin d))‖ = 1 := by
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
  have hx : ‖x‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := x.norm_sq_eq
  change _ ↔ ‖x‖ = 1
  rw [IsUnitVec, ← hx, sq_eq_one_iff]
  exact ⟨fun h => h.resolve_right (by linarith only [norm_nonneg x]), Or.inl⟩

private theorem expect_eq_inner {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    expect M w = (inner ℂ (WithLp.toLp 2 w) ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M (WithLp.toLp 2 w))).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, WithLp.ofLp_toLp, dotProduct_comm]
  rfl

private theorem sylvester_quad_bound {d : ℕ} (R : Fin d → ℝ) (hR : ∀ i, 0 < R i)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (w : Fin d → ℂ) :
    |expect M w| ≤ ‖invSylvester R M‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin d))‖ *
      ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (diagonal (fun i => (R i : ℂ))) (WithLp.toLp 2 w)‖ := by
  let D := diagonal fun i => (R i : ℂ)
  let S := invSylvester R M
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i => by simp)
  have hDsym : (L D).toLinearMap.IsSymmetric := by
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    exact isSymmetric_toEuclideanLin_iff.mpr hD
  have hSsym : (L S).toLinearMap.IsSymmetric := by
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    exact isSymmetric_toEuclideanLin_iff.mpr (invSylvester_isHermitian R hM)
  have hquadratic : expect M w = (inner ℂ (L D x) (L S x)).re := by
    rw [expect_eq_inner]
    change (inner ℂ x (L M x)).re = _
    have hL : L M = (1 / 2 : ℂ) • (L D * L S + L S * L D) := by
      rw [← map_mul, ← map_mul, ← map_add, ← map_smul, ← sylvester_inv R hR M]
    rw [hL]
    simp only [_root_.smul_apply, _root_.add_apply, mul_apply_eq_comp,
      inner_smul_right, inner_add_right]
    have hDx : inner ℂ x (L D (L S x)) = inner ℂ (L D x) (L S x) := (hDsym x (L S x)).symm
    have hSx : inner ℂ x (L S (L D x)) = inner ℂ (L S x) (L D x) := (hSsym x (L D x)).symm
    rw [hDx, hSx, ← inner_conj_symm (L D x) (L S x)]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.conj_re]
    ring
  rw [hquadratic]
  change _ ≤ ‖S‖ * ‖x‖ * ‖L D x‖
  calc
    _ ≤ ‖inner ℂ (L D x) (L S x)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖L D x‖ * ‖L S x‖ := norm_inner_le_norm _ _
    _ ≤ ‖L D x‖ * (‖S‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((L S).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

private theorem trace_invSylvester {d : ℕ} (R : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℂ)
    (w : Fin d → ℂ) : rtr (invSylvester R (MixedCloning.Optimal.pure w) * M) =
      expect (invSylvester R M) w := by
  have hcomplex : (invSylvester R (MixedCloning.Optimal.pure w) * M).trace =
      star w ⬝ᵥ (invSylvester R M *ᵥ w) := by
    simp only [Matrix.trace, Matrix.diag, mul_apply, dotProduct, mulVec, invSylvester,
      MixedCloning.Optimal.pure, Pi.star_apply, Complex.star_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (R j)]
    ring
  exact congrArg Complex.re hcomplex

private theorem diagonal_relErr_of_invSylvester {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian)
    (hbound : ‖invSylvester (fun i => Real.sqrt (1 + (n : ℝ) / d * a i)) M‖ ≤ 432 * (d : ℝ) / n) :
    ∀ w, IsUnitVec w → |expect M w| ≤
      432 * Real.sqrt ((d / n : ℝ) * (expect (diagonal (fun i => (a i : ℂ))) w + d / n)) := by
  intro w hw
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let R i := Real.sqrt (1 + (n : ℝ) / d * a i)
  let D := diagonal fun i => (R i : ℂ)
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  have hR (i : Fin d) : 0 < R i := Real.sqrt_pos.2 (by have := ha i; positivity)
  have hRsq (i : Fin d) : R i ^ 2 = 1 + (n : ℝ) / d * a i :=
    Real.sq_sqrt (by have := ha i; positivity)
  have hx : ‖x‖ = 1 := (unitVec_iff_euclidean_norm w).mp hw
  have he : expect (diagonal (fun i => (a i : ℂ))) w = ∑ i, a i * ‖w i‖ ^ 2 := by
    unfold expect dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, mul_comm (conj (w i)),
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm : ‖L D x‖ ^ 2 = 1 + (n : ℝ) / d * expect (diagonal (fun i => (a i : ℂ))) w := by
    rw [EuclideanSpace.norm_sq_eq, he]
    simp only [L, D, ofLp_toEuclideanCLM, x, mulVec_diagonal, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, fun i => abs_of_pos (hR i), hRsq, add_mul,
      one_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i, ‖w i‖ ^ 2 = 1 from hw]
  have hrad : (d / n : ℝ) * (expect (diagonal (fun i => (a i : ℂ))) w + d / n) =
      ((d : ℝ) / n * ‖L D x‖) ^ 2 := by
    rw [mul_pow, hnorm]
    field_simp
    ring
  have hfactor : 0 ≤ (d : ℝ) / n * ‖L D x‖ := by positivity
  rw [hrad, Real.sqrt_sq hfactor]
  have h := sylvester_quad_bound R hR hM w
  change _ ≤ ‖invSylvester R M‖ * ‖x‖ * ‖L D x‖ at h
  rw [hx, mul_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hbound (norm_nonneg _)).trans_eq (by ring))

open Unitary in
private theorem expect_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    expect (conjStarAlgAut ℂ _ U M) w = expect M ((↑(star U) : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) := by
  unfold expect
  rw [conjStarAlgAut_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have h : star w ᵥ* (U : Matrix (Fin d) (Fin d) ℂ) =
      star ((↑(star U) : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) := by
    simpa [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star] using
      (star_mulVec (↑(star U) : Matrix (Fin d) (Fin d) ℂ) w).symm
  rw [h, Unitary.coe_star]

open Unitary in
private theorem unitVec_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (w : Fin d → ℂ)
    (hw : IsUnitVec w) : IsUnitVec ((↑U : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) := by
  have hnorm (v : Fin d → ℂ) : expect 1 v = ∑ i, ‖v i‖ ^ 2 := by
    rw [expect_eq_inner, map_one, one_apply_eq_self]
    rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
    exact EuclideanSpace.norm_sq_eq _
  unfold IsUnitVec at hw ⊢
  rw [← hnorm]
  have h := expect_conjugation (star U) 1 w
  simp only [map_one, star_star] at h
  rw [← h, hnorm]
  exact hw

private theorem invSylvester_observable {d : ℕ} (R : Fin d → ℝ) (hR : ∀ i, 1 ≤ R i)
    (w : Fin d → ℂ) (hw : IsUnitVec w) :
    let O := invSylvester R (MixedCloning.Optimal.pure w)
    O.IsHermitian ∧ opNorm O ≤ 1 := by
  let O := invSylvester R (MixedCloning.Optimal.pure w)
  have hp : (MixedCloning.Optimal.pure w).IsHermitian := IsHermitian.ext fun i j => by
    simp [MixedCloning.Optimal.pure, mul_comm]
  have hO := invSylvester_isHermitian R hp
  refine ⟨hO, ?_⟩
  let L := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) O
  have hL : L.toLinearMap.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hO
  have hentry (i j : Fin d) : ‖O i j‖ ≤ ‖w i‖ * ‖w j‖ := by
    have hsum : 2 ≤ R i + R j := by linarith only [hR i, hR j]
    have hpos : 0 < R i + R j := by linarith only [hsum]
    have hcoef : 2 / (R i + R j) ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa using hsum)
    simp only [O, invSylvester, MixedCloning.Optimal.pure, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos two_pos hpos), RCLike.norm_conj]
    exact mul_le_of_le_one_left (by positivity) hcoef
  have hquad (x : EuclideanSpace ℂ (Fin d)) : |L.reApplyInnerSelf x| ≤ ‖x‖ ^ 2 := by
    let v := WithLp.ofLp x
    have hv : L.reApplyInnerSelf x = (star v ⬝ᵥ (O *ᵥ v)).re := by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re]
      have h := (expect_eq_inner O v).symm
      rw [show WithLp.toLp 2 v = x from WithLp.toLp_ofLp _ _] at h
      exact h
    rw [hv]
    have e : star v ⬝ᵥ (O *ᵥ v) = ∑ i, ∑ j, conj (v i) * O i j * v j := by
      simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum, mul_assoc]
    have hwv : (∑ i, ‖v i‖ * ‖w i‖) ≤ ‖x‖ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖)
      rw [← x.norm_sq_eq, show ∑ i, ‖w i‖ ^ 2 = 1 from hw, Real.sqrt_one, mul_one,
        Real.sqrt_sq (norm_nonneg _)] at h
      exact h
    calc
      _ ≤ ‖star v ⬝ᵥ (O *ᵥ v)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i, ∑ j, ‖conj (v i) * O i j * v j‖ := by
        rw [e]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, (‖v i‖ * ‖w i‖) * (‖v j‖ * ‖w j‖) := by
        gcongr with i _ j _
        simp only [norm_mul, RCLike.norm_conj]
        calc
          _ ≤ ‖v i‖ * (‖w i‖ * ‖w j‖) * ‖v j‖ := by gcongr; exact hentry i j
          _ = _ := by ring
      _ = (∑ i, ‖v i‖ * ‖w i‖) ^ 2 := by rw [pow_two, Finset.sum_mul_sum]
      _ ≤ _ := by gcongr
  change ‖L‖ ≤ 1
  rw [L.norm_eq_iSup_rayleighQuotient hL]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  simp only [ContinuousLinearMap.rayleighQuotient, abs_div, abs_pow, abs_norm]
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (by simpa using hquad x)

private theorem invSylvester_variance {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (w : Fin d → ℂ) (hw : IsUnitVec w) :
    let O := invSylvester (fun i => Real.sqrt (1 + (n : ℝ) / d * a i))
      (MixedCloning.Optimal.pure w)
    rtr (O * O) ≤ 1 ∧
      rtr (O * O * diagonal (fun i => (a i : ℂ))) ≤ 4 * (d : ℝ) / n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let R i := Real.sqrt (1 + (n : ℝ) / d * a i)
  let O := invSylvester R (MixedCloning.Optimal.pure w)
  have hRsq (i : Fin d) : R i ^ 2 = 1 + (n : ℝ) / d * a i :=
    Real.sq_sqrt (by have := ha i; positivity)
  have hR (i : Fin d) : 1 ≤ R i := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ R i := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by have := ha i; positivity))
  have hpos (i j : Fin d) : 0 < R i + R j := by linarith only [hR i, hR j]
  have hO : O.IsHermitian := (invSylvester_observable R hR w hw).1
  have entry (i j : Fin d) : ‖O i j‖ ^ 2 =
      (2 / (R i + R j)) ^ 2 * (‖w i‖ ^ 2 * ‖w j‖ ^ 2) := by
    simp only [O, invSylvester, MixedCloning.Optimal.pure, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos two_pos (hpos i j)), RCLike.norm_conj, mul_pow]
  have diagSq (i : Fin d) : ((O * O) i i).re = ∑ j, ‖O i j‖ ^ 2 := by
    rw [mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hO.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have sumNorm : ∑ i : Fin d, ∑ j : Fin d, ‖w i‖ ^ 2 * ‖w j‖ ^ 2 = 1 := by
    rw [← Finset.sum_mul_sum, show ∑ i, ‖w i‖ ^ 2 = 1 from hw, one_mul]
  constructor
  · change rtr (O * O) ≤ 1
    rw [rtr, Matrix.trace, Complex.re_sum, ← sumNorm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.diag, diagSq]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [entry]
    apply mul_le_of_le_one_left (by positivity)
    have hcoef : 2 / (R i + R j) ≤ 1 := (div_le_iff₀ (hpos i j)).mpr (by linarith only [hR i, hR j])
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ 2 / (R i + R j)) hcoef 2
  · change rtr (O * O * diagonal (fun i => (a i : ℂ))) ≤ _
    rw [rtr, Matrix.trace, Complex.re_sum]
    calc
      _ = ∑ i, ∑ j, a i * ‖O i j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, diagSq, mul_comm _ (a i), Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, (4 * (d : ℝ) / n) * (‖w i‖ ^ 2 * ‖w j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [entry, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hden : 0 < (R i + R j) ^ 2 := sq_pos_of_pos (hpos i j)
        rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_div_assoc, div_le_iff₀ hden]
        have hmono : (n : ℝ) / d * a i ≤ (R i + R j) ^ 2 := by
          have H : (R i) ^ 2 ≤ (R i + R j) ^ 2 := by
            apply pow_le_pow_left₀ (by linarith only [hR i]) _ 2
            linarith only [hR j]
          rw [hRsq] at H
          linarith only [H]
        have hmul := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 4 * (d : ℝ) / n by positivity)
        convert hmul using 1
        field_simp
      _ = _ := by
        simp only [← Finset.mul_sum]
        have hunit : ∑ i, ‖w i‖ ^ 2 = 1 := hw
        simp only [hunit, mul_one]

open Unitary in
private theorem rtr_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) : rtr (conjStarAlgAut ℂ _ U M) = rtr M := by
  unfold rtr
  rw [conjStarAlgAut_apply, trace_mul_cycle (U : Matrix (Fin d) (Fin d) ℂ) M _,
    Unitary.coe_star_mul_self, one_mul]

open Unitary in
private theorem opNorm_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) : opNorm (conjStarAlgAut ℂ _ U M) = opNorm M := by
  unfold opNorm
  rw [conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

private theorem rtr_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    rtr (A - B) = rtr A - rtr B := by
  unfold rtr
  rw [Matrix.trace_sub, Complex.sub_re]

private theorem hermitian_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) :
    (conjStarAlgAut ℂ _ U M).IsHermitian := by
  rw [conjStarAlgAut_apply, ← Unitary.coe_star, Matrix.mul_assoc]
  have h := isHermitian_conjTranspose_mul_mul ((star U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ) hM
  simpa only [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, star_star, Matrix.mul_assoc] using h

private theorem expect_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    expect (A - B) w = expect A w - expect B w := by
  unfold expect
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]

private theorem subGamma_mono_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v v' c : ℝ} (h : IsSubGamma μ X v c) (hv : v ≤ v') :
    IsSubGamma μ X v' c := by
  refine ⟨h.1, h.2.1, fun t ht => ⟨(h.2.2 t ht).1, (h.2.2 t ht).2.trans ?_⟩⟩
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) (by positivity)

private theorem continuous_mixEst {d r : ℕ} (n : ℕ) :
    Continuous (mixEst (d := d) (r := r) n) := by
  refine continuous_matrix fun i j => ?_
  unfold mixEst ptrace2
  refine continuous_finsetSum _ fun z _ => ?_
  simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
  fun_prop

private theorem mixJoint_quadratic_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    (M : Ω → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ p, (M p).IsHermitian)
    (hm : ∀ i j, Measurable (fun p => M p i j))
    (h : ∀ w, IsUnitVec w → IsSubGamma μ (fun p => expect (M p) w)
      (36 * (d : ℝ) / (n : ℝ)^2) (2 / n) ∧ (∫ p, expect (M p) w ∂μ) = 0) :
    ENNReal.ofReal 0.99 ≤ μ {p | opNorm (M p) ≤ 432 * (d : ℝ) / n} := by
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  let T := fun p => L (M p)
  have hT (p : Ω) : (T p).toLinearMap.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hM p)
  have he (p : Ω) (x : EuclideanSpace ℂ (Fin d)) :
      (T p).reApplyInnerSelf x = expect (M p) (WithLp.ofLp x) := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re]
    exact (expect_eq_inner (M p) (WithLp.ofLp x)).symm
  refine symmetric_op_concentration d n hd hn T hT ?_ ?_
  · intro x
    simp only [he, expect, dotProduct, mulVec]
    exact Complex.continuous_re.measurable.comp <| Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ => (hm i j).mul measurable_const)
  · intro x hx
    let w := WithLp.ofLp x
    have hw : IsUnitVec w := (unitVec_iff_euclidean_norm w).mpr hx
    obtain ⟨hsub, hmean⟩ := h w hw
    simpa only [he, hmean, sub_zero, w] using subgamma_cardinal_tail
      (show (0 : ℝ) < n from Nat.cast_pos.mpr hn) (Nat.cast_nonneg d) hsub

set_option maxHeartbeats 400000 in
theorem relative_error_of_unbiased_subgamma
    (d r n : ℕ) (hd : 0 < d) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ)
    (hmean : ∀ O : Matrix (Fin d) (Fin d) ℂ, O.IsHermitian → opNorm O ≤ 1 →
      (∫ p, rtr (O * mixEst n p.2) ∂mixJoint d r n ψ) = rtr (O * ρ)) :
    ENNReal.ofReal 0.99 ≤ mixJoint d r n ψ {p | RelErr 432 n ρ (mixEst n p.2)} := by
  let μ := mixJoint d r n ψ
  let U := hρ.1.isHermitian.eigenvectorUnitary
  let C := conjStarAlgAut ℂ _ U
  let a : Fin d → ℝ := hρ.1.isHermitian.eigenvalues
  let R i := Real.sqrt (1 + (n : ℝ) / d * a i)
  let A := diagonal fun i => (a i : ℂ)
  let M := fun p : Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ) =>
    invSylvester R (C.symm (mixEst n p.2 - ρ))
  have hρA : C A = ρ := hρ.1.isHermitian.spectral_theorem.symm
  have ha (i : Fin d) : 0 ≤ a i := hρ.1.eigenvalues_nonneg i
  have hR (i : Fin d) : 1 ≤ R i := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by positivity) (ha i)))
  have hMh (p) : (M p).IsHermitian := by
    change (invSylvester R (C.symm (mixEst n p.2 - ρ))).IsHermitian
    apply invSylvester_isHermitian
    change ((conjStarAlgAut ℂ _ U).symm (mixEst n p.2 - ρ)).IsHermitian
    rw [conjStarAlgAut_symm]
    exact hermitian_conjugation (star U) ((mixEst_isHermitian n p.2).sub hρ.1.isHermitian)
  have hMcont : Continuous M := by
    have hc : Continuous (fun p : Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ) =>
        C.symm (mixEst n p.2 - ρ)) := by
      dsimp only [C]
      simp_rw [conjStarAlgAut_symm_apply]
      exact (continuous_const.matrix_mul ((continuous_mixEst n).comp continuous_snd |>.sub
        continuous_const)).matrix_mul continuous_const
    unfold M invSylvester
    exact continuous_matrix fun i j => continuous_const.mul (hc.matrix_elem i j)
  have hobs (w : Fin d → ℂ) (hw : IsUnitVec w) :
      IsSubGamma μ (fun p => expect (M p) w) (36 * (d : ℝ) / (n : ℝ)^2) (2 / n) ∧
        (∫ p, expect (M p) w ∂μ) = 0 := by
    let O := invSylvester R (MixedCloning.Optimal.pure w)
    obtain ⟨hOh, hOn⟩ := invSylvester_observable R hR w hw
    have hCOh : (C O).IsHermitian := hermitian_conjugation U hOh
    have hCOn : opNorm (C O) ≤ 1 := (opNorm_conjugation U O).trans_le hOn
    let X := fun p : Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ) =>
      rtr (C O * mixEst n p.2)
    let m := rtr (C O * ρ)
    let v := 2 * ((2 * r * rtr (C O * C O) + 4 * n * rtr (C O * C O * ρ)) / (n : ℝ) ^ 2)
    have hX : IsSubGamma μ X v (2 / n) := by
      simpa [X, μ, v, div_eq_mul_inv] using (proposition_4_7 d r n hn hrd ρ hρ ψ hψ (C O) hCOn).2 hCOh
    have := hX.1
    have hm : (∫ p, X p ∂μ) = m := hmean (C O) hCOh hCOn
    have hX' (p) : expect (M p) w = X p - m := by
      change expect (invSylvester R (C.symm (mixEst n p.2 - ρ))) w = _
      rw [← trace_invSylvester]
      change rtr (O * C.symm (mixEst n p.2 - ρ)) = _
      rw [← rtr_conjugation U (O * C.symm (mixEst n p.2 - ρ))]
      change rtr (C (O * C.symm (mixEst n p.2 - ρ))) = _
      rw [map_mul, StarAlgEquiv.apply_symm_apply, mul_sub, rtr_sub]
    have he : (∫ p, expect (M p) w ∂μ) = 0 := by
      simp_rw [hX']
      rw [integral_sub hX.2.1 (integrable_const m), integral_const, probReal_univ, one_smul, hm, sub_self]
    have hY : IsSubGamma μ (fun p => expect (M p) w) v (2 / n) := by
      refine ⟨hX.1, ?_, fun t ht => ?_⟩
      · simp_rw [hX']
        exact hX.2.1.sub (integrable_const m)
      · rw [he]
        simpa only [hX', sub_zero, hm] using hX.2.2 t ht
    obtain ⟨hTr, hTrA⟩ := invSylvester_variance hd hn a ha w hw
    have hboundTrace : rtr (C O * C O) ≤ 1 := by
      rw [← map_mul]
      exact (rtr_conjugation U _).trans_le hTr
    have hboundTraceRho : rtr (C O * C O * ρ) ≤ 4 * (d : ℝ) / n := by
      rw [← hρA, ← map_mul, ← map_mul]
      exact (rtr_conjugation U _).trans_le hTrA
    have hv : v ≤ 36 * (d : ℝ) / (n : ℝ)^2 := by
      have hrd' : (r : ℝ) ≤ d := by exact_mod_cast hrd
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hh₁ : 2 * (r : ℝ) * rtr (C O * C O) ≤ 2 * (d : ℝ) := by
        exact (mul_le_mul_of_nonneg_left hboundTrace (by positivity)).trans
          (by simpa using mul_le_mul_of_nonneg_left hrd' (show 0 ≤ (2 : ℝ) by norm_num))
      have hh₂ : 4 * (n : ℝ) * rtr (C O * C O * ρ) ≤ 16 * (d : ℝ) := by
        refine (mul_le_mul_of_nonneg_left hboundTraceRho (by positivity)).trans_eq ?_
        field_simp
        ring
      change 2 * ((_ + _) / (n : ℝ) ^ 2) ≤ _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [hh₁, hh₂]
    exact ⟨subGamma_mono_variance hY hv, he⟩
  have hprob : IsProbabilityMeasure μ := by
    obtain ⟨i⟩ := (Fin.pos_iff_nonempty.mp hd)
    have hi : IsUnitVec (Pi.single i 1 : Fin d → ℂ) := by
      unfold IsUnitVec
      rw [Finset.sum_eq_single i] <;> simp +contextual
    exact (hobs _ hi).1.1
  have hconc := mixJoint_quadratic_concentration d n hd hn M hMh
    (fun i j => (hMcont.matrix_elem i j).measurable) hobs
  refine hconc.trans (measure_mono fun p hp => ?_)
  change RelErr 432 n ρ (mixEst n p.2)
  intro w hw
  let z := ((↑(star U) : Matrix (Fin d) (Fin d) ℂ)) *ᵥ w
  have hz : IsUnitVec z := unitVec_unitary (star U) w hw
  have hs : (C.symm (mixEst n p.2 - ρ)).IsHermitian := by
    change ((conjStarAlgAut ℂ _ U).symm (mixEst n p.2 - ρ)).IsHermitian
    rw [conjStarAlgAut_symm]
    exact hermitian_conjugation (star U) ((mixEst_isHermitian n p.2).sub hρ.1.isHermitian)
  have hp' : ‖invSylvester R (C.symm (mixEst n p.2 - ρ))‖ ≤ 432 * (d : ℝ) / n := hp
  have h := diagonal_relErr_of_invSylvester hd hn a ha _ hs hp' z hz
  have h₁ : expect (mixEst n p.2 - ρ) w = expect (C.symm (mixEst n p.2 - ρ)) z := by
    simpa only [C, StarAlgEquiv.apply_symm_apply] using expect_conjugation U
      (C.symm (mixEst n p.2 - ρ)) w
  have h₂ : expect ρ w = expect A z := hρA ▸ expect_conjugation U A w
  rw [h₁, h₂]
  exact h


private theorem overlap_pow_expand {a : Type} [Fintype a] (n : ℕ) (u v : a → ℂ) :
    (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i : Fin n → a, ∑ j : Fin n → a,
        (∏ t, u (j t) * conj (u (i t))) * tensorPower n (MixedCloning.Optimal.pure v) i j := by
  have hnorm : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ((star v ⬝ᵥ u) * conj (star v ⬝ᵥ u)) ^ n := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
  rw [hnorm, mul_pow]
  have T (f : a → ℂ) : (∑ x, f x) ^ n = ∑ i : Fin n → a, ∏ t, f (i t) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) x => f x))
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  rw [T, T, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  change _ = (∏ t, u (j t) * conj (u (i t))) * ∏ t, v (i t) * conj (v (j t))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem column_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) = 1 := by
  classical
  have hu' : ∑ x, u x * conj (u x) = 1 := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have H (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) =
        ∏ t, u (i t) * conj (u (i t)) := by
    rw [Finset.sum_eq_single (i ∘ π)]
    · have hπ : i = (i ∘ π) ∘ π.symm := by ext t; simp
      unfold permMatrix
      rw [if_pos hπ, mul_one]
      simp only [Function.comp_apply, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp π (fun t => u (i t))]
    · intro j _ hj
      have h : i ≠ j ∘ π.symm := fun h => hj (by rw [h]; ext t; simp)
      simp [permMatrix, h]
    · simp
  simp_rw [H]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => u x * conj (u x)), hu', Finset.prod_const_one]

private theorem slot_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (x y : a) (π : Equiv.Perm (Fin (n+1))) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)) =
    if π 0 = 0 then (if x = y then 1 else 0) else u x * conj (u y) := by
  classical
  let normalize (v : a) : ℂ := u v * conj (u v)
  have hnorm : ∑ v, normalize v = 1 := by
    simp_rw [normalize, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have hm (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) *
        permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)) =
      if y = Fin.cons (α := fun _ => a) x i (π 0) then
        ∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) * conj (u (i t)) else 0 := by
    let j₀ (t : Fin n) := Fin.cons (α := fun _ => a) x i (π t.succ)
    have huv (j : Fin n → a) : Fin.cons (α := fun _ => a) x i = Fin.cons (α := fun _ => a) y j ∘ π.symm ↔
        y = Fin.cons (α := fun _ => a) x i (π 0) ∧ j = j₀ := by
      constructor
      · intro h
        constructor
        · have hh := congrFun h (π 0)
          simpa using hh.symm
        · ext t
          have hh := congrFun h (π t.succ)
          simpa [j₀] using hh.symm
      · intro ⟨hy, hj⟩
        ext t
        have ht : t = π (π.symm t) := (π.apply_symm_apply t).symm
        conv_lhs => rw [ht]
        simp only [Function.comp_apply]
        refine Fin.cases ?_ (fun k => ?_) (π.symm t)
        · simpa using hy.symm
        · rw [Fin.cons_succ, hj]
    rw [Finset.sum_eq_single j₀]
    · unfold permMatrix
      by_cases h : y = Fin.cons (α := fun _ => a) x i (π 0)
      · rw [if_pos ((huv j₀).mpr ⟨h, rfl⟩), if_pos h, mul_one]
      · rw [if_neg (fun H => h ((huv j₀).mp H).1), if_neg h, mul_zero]
    · intro j _ hj
      simp [permMatrix, huv, hj]
    · simp
  simp_rw [hm]
  let p := (Equiv.Perm.decomposeFin π).1
  let e := (Equiv.Perm.decomposeFin π).2
  have hπ : Equiv.Perm.decomposeFin.symm (p, e) = π := Equiv.symm_apply_apply _ _
  have hp₀ : π 0 = p := by rw [← hπ, Equiv.Perm.decomposeFin_symm_apply_zero]
  have hpS (t : Fin n) : π t.succ = Equiv.swap 0 p (e t).succ := by rw [← hπ, Equiv.Perm.decomposeFin_symm_apply_succ]
  have hpFormula : ∀ t : Fin n, π t.succ = Equiv.swap 0 p (e t).succ := hpS
  rw [hp₀]
  revert hpFormula
  refine Fin.cases ?_ (fun k => ?_) p
  · intro hperm
    by_cases hxy : x = y
    · subst y
      have he (i : Fin n → a) : (∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) * conj (u (i t))) =
          ∏ t, normalize (i t) := by
        have hv : ∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) = ∏ t, u (i t) := by
          simp only [hperm, Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
          exact Equiv.prod_comp e (fun t => u (i t))
        simp only [Finset.prod_mul_distrib, normalize, hv]
      simp only [Fin.cons_zero, ↓reduceIte, he]
      rw [← Fintype.prod_sum, hnorm, Finset.prod_const_one]
    · simp [hxy, Ne.symm hxy]
  · intro hperm
    simp only [Fin.succ_ne_zero, if_false, Fin.cons_succ]
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      have hprod (i : Fin (m+1) → a) (hy : y = i k) :
          (∏ t : Fin (m+1), u ((Fin.cons (α := fun _ => a) x i) (π t.succ)) * conj (u (i t))) =
            u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) := by
        simp only [hperm, Finset.prod_mul_distrib]
        rw [Equiv.prod_comp e (fun t => u (Fin.cons (α := fun _ => a) x i (Equiv.swap 0 k.succ t.succ)))]
        have hg (t : Fin (m+1)) : Fin.cons (α := fun _ => a) x i (Equiv.swap 0 k.succ t.succ) = (Function.update i k x) t := by
          by_cases ht : t = k
          · subst t
            simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using ht), Fin.cons_succ,
              Function.update_of_ne ht]
        simp_rw [hg]
        rw [Fin.prod_univ_succAbove (fun t => u (Function.update i k x t)) k,
          Fin.prod_univ_succAbove (fun t => conj (u (i t))) k, Function.update_self, ← hy]
        simp only [Function.update_of_ne (Fin.succAbove_ne _ _), normalize, Finset.prod_mul_distrib]
        ring
      have hreplace (i : Fin (m+1) → a) :
          (if y = i k then ∏ t : Fin (m+1), u ((Fin.cons (α := fun _ => a) x i) (π t.succ)) * conj (u (i t)) else 0) =
            if y = i k then u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) else 0 := by
        split_ifs with hi
        · exact hprod i hi
        · rfl
      simp_rw [hreplace]
      let E := Fin.insertNthEquiv (fun _ : Fin (m+1) => a) k
      rw [← Equiv.sum_comp E (fun i => if y = i k then
        u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) else 0)]
      simp only [E, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, ← Finset.mul_sum, ← Fintype.prod_sum, hnorm, Finset.prod_const_one, mul_one]
      · intro v _ hv
        simp [Ne.symm hv]
      · simp





private theorem perm_weight_sum (n : ℕ) (a b : ℂ) :
    (∑ π : Equiv.Perm (Fin (n+1)), if π 0 = 0 then a else b) =
      (n.factorial : ℂ) * (a + (n : ℂ) * b) := by
  classical
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm (fun π => if π 0 = 0 then a else b)]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem weight_normalizer {d n : ℕ} (hd : 0 < d) :
    (symDimension d n : ℂ) * (1 / (∏ j : Fin n, (d + (j : ℕ) : ℂ))) * n.factorial = 1 := by
  have hprod : (∏ j : Fin n, (d + (j : ℕ) : ℂ)) = ↑(d.ascFactorial n) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    push_cast
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (d : ℂ) + (j : ℂ)) n
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
  simp only [symDimension, Nat.add_comm n d]
  have hchoose : 0 < (d + n - 1).choose n := Nat.choose_pos (by omega)
  have hcn : ((d + n - 1).choose n : ℂ) ≠ 0 := by exact_mod_cast hchoose.ne'
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp





private theorem moment_overlap_next {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (x y : a)
    (hint : ∀ i j : Fin (n+1) → a,
      Integrable (fun v => tensorPower (n+1) (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin (n+1) → a,
      (∫ v, tensorPower (n+1) (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix (n+1) π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) * MixedCloning.Optimal.pure v x y ∂μ) =
      (1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial *
        ((if x = y then 1 else 0) + (n : ℂ) * MixedCloning.Optimal.pure u x y) := by
  classical
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  let J (v : a → ℂ) (i j : Fin n → a) := tensorPower (n+1) (MixedCloning.Optimal.pure v)
    (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) * MixedCloning.Optimal.pure v x y =
      ∑ i, ∑ j, f i j * J v i j := by
    rw [overlap_pow_expand n u v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [J, f, tensorPower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hi (i j : Fin n → a) : Integrable (fun v => f i j * J v i j) μ :=
    (hint _ _).const_mul _
  let c := 1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, J, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i)
    (Fin.cons (α := fun _ => a) y j))) = _
  let P (π : Equiv.Perm (Fin (n+1))) (i j : Fin n → a) :=
    permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)
  change (∑ i, ∑ j, f i j * (c * ∑ π, P π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, P π i j) = c * ∑ π, f i j * P π i j := by
    rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * P π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * P π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * P π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin (n+1))) :
          (∑ i, ∑ j, f i j * P π i j) = if π 0 = 0 then (if x = y then 1 else 0) else u x * conj (u y) :=
        slot_perm_sum n u hu x y π
      simp_rw [hsumπ, perm_weight_sum n, MixedCloning.Optimal.pure]
      ring





private theorem moment_overlap {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u)
    (hint : ∀ i j : Fin n → a,
      Integrable (fun v => tensorPower n (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin n → a,
      (∫ v, tensorPower n (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix n π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) ∂μ) =
      (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial := by
  classical
  let c := 1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i, ∑ j, f i j * tensorPower n (MixedCloning.Optimal.pure v) i j := overlap_pow_expand n u v
  have hi (i j : Fin n → a) : Integrable
      (fun v => f i j * tensorPower n (MixedCloning.Optimal.pure v) i j) μ := (hint _ _).const_mul _
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix n π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, permMatrix n π i j) =
      c * ∑ π, f i j * permMatrix n π i j := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * permMatrix n π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * permMatrix n π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * permMatrix n π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin n)) : (∑ i, ∑ j, f i j * permMatrix n π i j) = 1 :=
        column_perm_sum n u hu π
      simp only [hsumπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, c]

private theorem weighted_gps_mean {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (hn : 0 < n) (hd : 0 < Fintype.card a) (u : a → ℂ) (hu : IsUnitVec u) (x y : a)
    (hHint : ∀ m (i j : Fin m → a), Integrable
      (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) μ)
    (hHM : ∀ m (i j : Fin m → a),
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j) :
    ∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂μ = MixedCloning.Optimal.pure u x y := by
  let D := Fintype.card a
  let W := fun v : a → ℂ => (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ)
  let P := fun v : a → ℂ => MixedCloning.Optimal.pure v x y
  let I := (1 : Matrix a a ℂ) x y
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have hW : Integrable W μ := by
    simp_rw [W, overlap_pow_expand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hHint _ i j).const_mul (f i j)
  have hWP : Integrable (fun v => W v * P v) μ := by
    have he (v : a → ℂ) : W v * P v = ∑ i, ∑ j, f i j * tensorPower (n+1)
        (MixedCloning.Optimal.pure v) (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j) := by
      dsimp only [W]
      rw [overlap_pow_expand, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, tensorPower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, P]
      ring
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hHint _ _ _).const_mul _
  have he (v : a → ℂ) : (hayashiWeight n u v : ℂ) * gpsEst n v x y =
      ((symDimension D n : ℂ) * ((D + n : ℂ) / n)) * (W v * P v) -
        ((symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I)) * W v := by
    simp only [hayashiWeight, gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast, P, W, D, I]
    ring
  simp_rw [he]
  rw [integral_sub (hWP.const_mul _) (hW.const_mul _), integral_const_mul, integral_const_mul]
  have H1 := moment_overlap n u hu (hHint n) (hHM n)
  have H2 := moment_overlap_next n u hu x y (hHint (n+1)) (hHM (n+1))
  change (∫ v, W v ∂μ) = _ at H1
  change (∫ v, W v * P v ∂μ) = _ at H2
  rw [H1, H2]
  have hprod : (∏ j : Fin (n+1), (D + (j : ℕ) : ℂ)) =
      (∏ j : Fin n, (D + (j : ℕ) : ℂ)) * (D + n : ℂ) := by
    rw [Fin.prod_univ_castSucc]
    simp
  change _ = MixedCloning.Optimal.pure u x y
  rw [show (if x = y then (1 : ℂ) else 0) = I from Matrix.one_apply.symm, hprod]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hDn : (D + n : ℂ) ≠ 0 := by exact_mod_cast (show D + n ≠ 0 by omega)
  have hP : (∏ j : Fin n, (D + (j : ℕ) : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (show D + j.val ≠ 0 by omega)
  have hnormal := weight_normalizer (n := n) hd
  change (symDimension D n : ℂ) * (1 / (∏ j : Fin n, (D + (j : ℕ) : ℂ))) * n.factorial = 1 at hnormal
  let K : ℂ := ∏ j : Fin n, (D + (j : ℕ) : ℂ)
  change (symDimension D n : ℂ) * (1 / K) * n.factorial = 1 at hnormal
  change (symDimension D n : ℂ) * ((D + n : ℂ) / n) *
      (1 / (K * (D + n : ℂ)) * n.factorial * (I + (n : ℂ) * MixedCloning.Optimal.pure u x y)) -
      ((symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I)) * (1 / K * n.factorial) = _
  have hfactor : ∀ J : ℂ,
      (symDimension D n : ℂ) * ((D + n : ℂ) / n) * (1 / (K * (D + n : ℂ)) * n.factorial * J) =
      ((symDimension D n : ℂ) * (1 / K) * n.factorial) * (J / n) := by
    intro J
    have : K ≠ 0 := hP
    field_simp
  rw [hfactor, hnormal, one_mul, show (symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I) * (1 / K * n.factorial) =
    ((symDimension D n : ℂ) * (1 / K) * n.factorial) * (I / n) by ring, hnormal, one_mul]
  field_simp
  ring

private theorem purification_dims {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {ψ : Fin d × Fin r → ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (hψ : IsPurification ρ ψ) :
    0 < d ∧ 0 < r := by
  constructor
  · by_contra! hd
    have : d = 0 := by omega
    subst d
    simpa [Matrix.trace] using hρ.2
  · by_contra! hr
    have : r = 0 := by omega
    subst r
    have hzero : ρ = 0 := by
      rw [← hψ]
      ext i j
      simp [ptrace2]
    have htrace := hρ.2
    rw [hzero, Matrix.trace_zero] at htrace
    exact zero_ne_one htrace

private theorem ptrace2_rotPurif {d r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    (ψ : Fin d × Fin r → ℂ) :
    ptrace2 (MixedCloning.Optimal.pure (rotPurif U ψ)) =
      ptrace2 (MixedCloning.Optimal.pure ψ) := by
  let V : Matrix (Fin r) (Fin r) ℂ := U
  have hU : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  ext i j
  change (∑ z, (∑ k, V z k * ψ (i,k)) * conj (∑ l, V z l * ψ (j,l))) =
    ∑ k, ψ (i,k) * conj (ψ (j,k))
  have hentry (l k : Fin r) : (∑ z, conj (V z l) * V z k) = (1 : Matrix (Fin r) (Fin r) ℂ) l k := by
    change (Vᴴ * V) l k = _
    rw [hU]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ l, ∑ k, (∑ z, conj (V z l) * V z k) * (ψ (i,k) * conj (ψ (j,l))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ k, ∑ l, (∑ z, conj (V z l) * V z k) * (ψ (i,k) * conj (ψ (j,l))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [hentry, Matrix.one_apply_eq, one_mul]
      · intro l _ hlk
        rw [hentry, Matrix.one_apply_ne hlk, zero_mul]
      · simp

private theorem purification_unit {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {ψ : Fin d × Fin r → ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (hψ : IsPurification ρ ψ) :
    IsUnitVec ψ := by
  have h := congrArg Complex.re hρ.2
  rw [← hψ] at h
  change (∑ i : Fin d, ∑ z : Fin r, ψ (i,z) * conj (ψ (i,z))).re = _ at h
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.one_re] at h
  rw [IsUnitVec, Fintype.sum_prod_type]
  exact h





private def firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (U : Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ) : a → ℂ :=
  fun x => (U : Matrix (Fin (Fintype.card a)) (Fin (Fintype.card a)) ℂ) (Fintype.equivFin a x) ⟨0, h⟩

private theorem continuous_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    Continuous (firstColumn h) :=
  continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _

private theorem unifPure_eq_map_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    unifPure a = (haar (Fintype.card a)).map (firstColumn h) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U x
  simp [firstColumn, Matrix.col]

private theorem continuous_hayashiWeight {X a : Type} [TopologicalSpace X] [Fintype a]
    (n : ℕ) {u v : X → a → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => hayashiWeight n (u x) (v x)) := by
  unfold hayashiWeight
  exact continuous_const.mul ((hv.star.dotProduct hu).norm.pow _)

private theorem continuous_rotPurif {d r : ℕ} (ψ : Fin d × Fin r → ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ => rotPurif U ψ) := by
  apply continuous_pi
  intro i
  unfold rotPurif
  exact continuous_finsetSum _ fun j _ => (continuous_subtype_val.matrix_elem _ _).mul continuous_const

private theorem continuous_gpsEst_entry {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (x y : a) : Continuous (fun v : a → ℂ => gpsEst n v x y) := by
  simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
  fun_prop

private theorem continuous_mixEst_entry {d r : ℕ} (n : ℕ) (x y : Fin d) :
    Continuous (fun v : Fin d × Fin r → ℂ => mixEst n v x y) := by
  change Continuous (fun v : Fin d × Fin r → ℂ => ∑ z : Fin r, gpsEst n v (x,z) (y,z))
  exact continuous_finsetSum _ fun z _ => continuous_gpsEst_entry n (x,z) (y,z)

private theorem weighted_gps_integrable {a : Type} [Fintype a] [DecidableEq a]
    (h : 0 < Fintype.card a) (n : ℕ) (u : a → ℂ) (x y : a) :
    Integrable (fun v => (hayashiWeight n u v : ℂ) * gpsEst n v x y) (unifPure a) := by
  rw [unifPure_eq_map_firstColumn h]
  have hc := (Complex.continuous_ofReal.comp (continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id)).mul
    (continuous_gpsEst_entry n x y)
  apply (integrable_map_measure hc.aestronglyMeasurable (continuous_firstColumn h).measurable.aemeasurable).mpr
  exact (hc.comp (continuous_firstColumn h)).integrable_of_hasCompactSupport isClosed_closure.isCompact

private theorem mixJoint_mean_entry_of_weighted_gps {d r : ℕ} (n : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ)
    (hGPS : ∀ u : Fin d × Fin r → ℂ, IsUnitVec u → ∀ x y,
      (∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂unifPure (Fin d × Fin r)) =
        MixedCloning.Optimal.pure u x y) (i j : Fin d) :
    (∫ p, mixEst n p.2 i j ∂mixJoint d r n ψ) = ρ i j := by
  let a := Fin d × Fin r
  let μ := haar r
  let ν := unifPure a
  let c : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℝ :=
    fun p => hayashiWeight n (rotPurif p.1 ψ) p.2
  let F := fun p : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) => mixEst n p.2 i j
  have hdim : 0 < Fintype.card a := by
    obtain ⟨hd, hr⟩ := purification_dims hρ hψ
    simp only [a, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hc : Continuous c := continuous_hayashiWeight n ((continuous_rotPurif ψ).comp continuous_fst) continuous_snd
  have hF : Continuous F := (continuous_mixEst_entry (r := r) n i j).comp continuous_snd
  have hF' : Continuous (fun p => (c p : ℂ) * F p) :=
    (Complex.continuous_ofReal.comp hc).mul hF
  have hInt : Integrable (fun p => (c p : ℂ) * F p) (μ.prod ν) := by
    have hprod : μ.prod ν = ((haar r).prod (haar (Fintype.card a))).map
        (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (continuous_firstColumn hdim).measurable,
        Measure.map_id, ← unifPure_eq_map_firstColumn hdim]
    rw [hprod]
    have hmap : Continuous (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
      continuous_id.prodMap (continuous_firstColumn hdim)
    have hm : Measurable (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
      measurable_id.prodMap (continuous_firstColumn hdim).measurable
    apply (integrable_map_measure hF'.aestronglyMeasurable hm.aemeasurable).mpr
    have hcont := (hF'.comp hmap).norm
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
    exact (integrable_const B).mono' (hF'.measurable.comp hm).aestronglyMeasurable <|
      Filter.Eventually.of_forall fun x => hB ⟨x, Set.mem_univ _, rfl⟩
  change (∫ p, F p ∂(μ.prod ν).withDensity fun p => ENNReal.ofReal (c p)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcpos (p) : 0 ≤ c p := by unfold c hayashiWeight; positivity
  simp_rw [ENNReal.toReal_ofReal (hcpos _), Complex.real_smul]
  rw [integral_prod _ hInt]
  have hinner (U : Matrix.unitaryGroup (Fin r) ℂ) :
      (∫ v, (c (U,v) : ℂ) * F (U,v) ∂ν) = ρ i j := by
    let u := rotPurif U ψ
    have huρ : IsPurification ρ u := (ptrace2_rotPurif U ψ).trans hψ
    have hu := purification_unit hρ huρ
    change (∫ v, (hayashiWeight n u v : ℂ) * (∑ z : Fin r, gpsEst n v (i,z) (j,z)) ∂ν) = _
    simp only [Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun z _ => weighted_gps_integrable hdim n u (i,z) (j,z))]
    calc
      _ = ∑ z : Fin r, MixedCloning.Optimal.pure u (i,z) (j,z) :=
        Finset.sum_congr rfl fun z _ => hGPS u hu (i,z) (j,z)
      _ = ρ i j := congrFun (congrFun huρ i) j
  simp_rw [hinner, integral_const, probReal_univ, one_smul]





private theorem mixJoint_weighted_integrable {d r : ℕ} (n : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ) (i j : Fin d) :
    Integrable (fun p => mixEst n p.2 i j) (mixJoint d r n ψ) := by
  let a := Fin d × Fin r
  let c : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℝ :=
    fun p => hayashiWeight n (rotPurif p.1 ψ) p.2
  let μ := haar r
  let ν := unifPure a
  let F : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℂ := fun p => mixEst n p.2 i j
  have hdim : 0 < Fintype.card a := by
    obtain ⟨hd, hr⟩ := purification_dims hρ hψ
    simp only [a, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hc : Continuous c := continuous_hayashiWeight n ((continuous_rotPurif ψ).comp continuous_fst) continuous_snd
  have hF : Continuous F := (continuous_mixEst_entry n i j).comp continuous_snd
  have hcpos (p) : 0 ≤ c p := by unfold c hayashiWeight; positivity
  change Integrable F ((μ.prod ν).withDensity fun p => ENNReal.ofReal (c p))
  have hc' : Measurable (fun p => ENNReal.ofReal (c p)) := hc.measurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul₀' hc'.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hcpos _), Complex.real_smul]
  have hF' : Continuous (fun p => (c p : ℂ) * F p) := (Complex.continuous_ofReal.comp hc).mul hF
  have hprod : μ.prod ν = ((haar r).prod (haar (Fintype.card a))).map
      (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (continuous_firstColumn hdim).measurable,
      Measure.map_id, ← unifPure_eq_map_firstColumn hdim]
  rw [hprod]
  have hmap : Continuous (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
    continuous_id.prodMap (continuous_firstColumn hdim)
  have hm : Measurable (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
    measurable_id.prodMap (continuous_firstColumn hdim).measurable
  apply (integrable_map_measure hF'.aestronglyMeasurable hm.aemeasurable).mpr
  have hcont := (hF'.comp hmap).norm
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
  exact (integrable_const B).mono' (hF'.measurable.comp hm).aestronglyMeasurable <|
    Filter.Eventually.of_forall fun x => hB ⟨x, Set.mem_univ _, rfl⟩

private theorem mixJoint_rtr_mean_of_weighted_gps {d r : ℕ} (n : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ)
    (hGPS : ∀ u : Fin d × Fin r → ℂ, IsUnitVec u → ∀ x y,
      (∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂unifPure (Fin d × Fin r)) =
        MixedCloning.Optimal.pure u x y) (O : Matrix (Fin d) (Fin d) ℂ) :
    (∫ p, rtr (O * mixEst n p.2) ∂mixJoint d r n ψ) = rtr (O * ρ) := by
  let μ := mixJoint d r n ψ
  let J : Fin d → Fin d → Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ) → ℂ :=
    fun i j p => O i j * mixEst n p.2 j i
  have hInt (i j : Fin d) : Integrable (J i j) μ :=
    (mixJoint_weighted_integrable n ρ hρ ψ hψ j i).const_mul _
  have hTr (p : Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ)) :
      (O * mixEst n p.2).trace = ∑ i, ∑ j, J i j p := rfl
  unfold rtr
  simp_rw [hTr]
  change (∫ p, RCLike.re (∑ i, ∑ j, J i j p) ∂μ) = _
  rw [integral_re (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
  apply congrArg Complex.re
  change (∑ i : Fin d, ∫ p, ∑ j : Fin d, J i j p ∂μ) = ∑ i : Fin d, ∑ j : Fin d, O i j * ρ j i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hInt i j)]
  exact Finset.sum_congr rfl fun j _ => by
    change (∫ p, O i j * mixEst n p.2 j i ∂μ) = O i j * ρ j i
    rw [integral_const_mul, mixJoint_mean_entry_of_weighted_gps n ρ hρ ψ hψ hGPS]

private theorem unitary_measure_eq (d : ℕ) :
    MixedCloning.Optimal.unitaryMeasurable d = (Subtype.instMeasurableSpace :
      MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)) := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
  have hB : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.borelSpace _
  exact hB.measurable_eq.symm

private theorem cast_probability {G : Type} {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hp : @IsProbabilityMeasure G s μ) :
    @IsProbabilityMeasure G t (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hp

private theorem cast_invariant {G : Type} [Mul G] {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hi : @Measure.IsMulLeftInvariant G s _ μ) :
    @Measure.IsMulLeftInvariant G t _ (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hi

private theorem map_cast_measure {G H : Type} [MeasurableSpace H] {s t : MeasurableSpace G}
    (h : s = t) (μ : @Measure G s) (g : G → H) :
    @Measure.map G H t _ g (cast (congrArg (fun m => @Measure G m) h) μ) =
      @Measure.map G H s _ g μ := by
  subst t
  rfl

private def normalizedHaarBasis (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
    (unitary_measure_eq d)) (haar d)
  probability := cast_probability (unitary_measure_eq d) (haar d) (haarProbability d)
  invariant U := by
    have h : Measure.IsMulLeftInvariant (haar d) := by unfold haar; infer_instance
    let μ' := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
      (unitary_measure_eq d)) (haar d)
    let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
    have : Measure.IsMulLeftInvariant μ' := cast_invariant (unitary_measure_eq d) (haar d) h
    exact map_mul_left_eq_self μ' U

private theorem transportHaarMoments
    (hHaar : ∀ {d : ℕ} (hd : 0 < d) (H : IncoherentPurity.Adaptive.HaarBasis d) (r : ℕ),
      (∀ i j, Integrable (fun v => IncoherentPurity.Adaptive.tensorPower
        (IncoherentPurity.Adaptive.outer v) r i j) (IncoherentPurity.Adaptive.pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v, IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) r i j
        ∂IncoherentPurity.Adaptive.pureHaar H) =
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),
          IncoherentPurity.Adaptive.permutationOp d r π)
    {a : Type} [Fintype a] (hd : 0 < Fintype.card a) (m : ℕ) (i j : Fin m → a) :
      Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) (unifPure a) ∧
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂unifPure a) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j := by
  classical
  let D := Fintype.card a
  let e := Fintype.equivFin a
  let vMap := fun v : Fin D → ℂ => fun x : a => v (e x)
  have hvMap : Measurable vMap := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let ν := IncoherentPurity.Adaptive.pureHaar (normalizedHaarBasis D)
  have hν : unifPure a = ν.map vMap := by
    unfold ν IncoherentPurity.Adaptive.pureHaar
    rw [dif_pos hd, unifPure, dif_pos hd]
    dsimp only [normalizedHaarBasis]
    rw [map_cast_measure (unitary_measure_eq D)]
    rw [Measure.map_map hvMap]
    · congr 1
      funext U x
      simp [vMap, e, Matrix.col]
    · exact (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  obtain ⟨hInt, hEq⟩ := hHaar hd (normalizedHaarBasis D) m
  have hf (v : Fin D → ℂ) : tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j =
      IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) m (e ∘ i) (e ∘ j) := rfl
  have hm : Measurable (fun v : a → ℂ => tensorPower m (MixedCloning.Optimal.pure v) i j) := by
    simp only [tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  rw [hν]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hvMap.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j) ν
    simp_rw [hf]
    exact hInt (e ∘ i) (e ∘ j)
  · rw [integral_map hvMap.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hf]
    have hentry := congrFun (congrFun hEq (e ∘ i)) (e ∘ j)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_add,
      Complex.ofReal_natCast] at hentry
    rw [hentry]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hperm : (e ∘ i) = (e ∘ j) ∘ π.symm ↔ i = j ∘ π.symm := by
      constructor
      · intro h
        funext t
        exact e.injective (congrFun h t)
      · rintro rfl
        rfl
    simp [IncoherentPurity.Adaptive.permutationOp, permMatrix, hperm]

end SpecBeyondKW

open SpecBeyondKW

theorem solution (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ) :
    mixJoint d r n ψ {p | RelErr 432 n ρ (mixEst n p.2)} ≥ ENNReal.ofReal 0.99 := by
  obtain ⟨hd, hr⟩ := purification_dims hρ hψ
  refine relative_error_of_unbiased_subgamma d r n hd hn hrd ρ hρ ψ hψ fun O _ _ => ?_
  refine mixJoint_rtr_mean_of_weighted_gps n ρ hρ ψ hψ ?_ O
  intro u hu x y
  have hD : 0 < Fintype.card (Fin d × Fin r) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hM := transportHaarMoments @HKOT23.BHH.local_haar_moments hD
  exact weighted_gps_mean n hn hD u hu x y (fun m i j => (hM m i j).1) (fun m i j => (hM m i j).2)
