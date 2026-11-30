-- Prove2me | solution 1 for BlockBochner.fact_10
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T09:49:31.138181+00:00
-- url     : https://prove2.me/submissions/7fe6a8b8-0e26-4bb9-94a1-791602667a49

import Mathlib

private lemma isUnit_of_selfAdjoint_bounded_below {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) (hsa : IsSelfAdjoint T)
    {c : ℝ} (hc : 0 < c) (hb : ∀ x : H, c * ‖x‖ ≤ ‖T x‖) : IsUnit T := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hle : c * ‖x - y‖ ≤ ‖T (x - y)‖ := hb (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at hle
    have hnorm0 : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · have hclosed : IsClosed (T.range : Set H) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u y hu hy
      choose x hx using hu
      have hxc : CauchySeq x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have huc : CauchySeq u := hy.cauchySeq
        rw [Metric.cauchySeq_iff] at huc
        obtain ⟨N, hN⟩ := huc (c * ε) (mul_pos hc hε)
        refine ⟨N, fun m hm n hn => ?_⟩
        have hdist : c * dist (x m) (x n) ≤ dist (u m) (u n) := by
          rw [dist_eq_norm, dist_eq_norm, ← hx m, ← hx n, ← map_sub]
          exact hb (x m - x n)
        have hdu := hN m hm n hn
        nlinarith
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hxc
      have hTx₀ : Filter.Tendsto (fun n => T (x n)) Filter.atTop (nhds (T x₀)) :=
        T.continuous.continuousAt.tendsto.comp hx₀
      have hu_eq : (fun n => T (x n)) = u := funext hx
      rw [hu_eq] at hTx₀
      exact ⟨x₀, tendsto_nhds_unique hTx₀ hy⟩
    have hker_eq : LinearMap.ker T.toLinearMap = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      change T x = 0 at hx
      have hle := hb x
      rw [hx, norm_zero] at hle
      have hnorm0 : ‖x‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
      exact norm_eq_zero.mp hnorm0
    have hcl_top : T.range.topologicalClosure = ⊤ := by
      have h1 := ContinuousLinearMap.orthogonal_ker T
      rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa] at h1
      change (LinearMap.ker T.toLinearMap)ᗮ = T.range.topologicalClosure at h1
      rw [hker_eq, Submodule.bot_orthogonal_eq_top] at h1
      exact h1.symm
    intro y
    have hy_cl : y ∈ closure (T.range : Set H) := by
      change y ∈ (T.range.topologicalClosure : Set H)
      rw [hcl_top]
      trivial
    exact hclosed.closure_subset hy_cl

private lemma norm_or_neg_norm_mem_spectrum_of_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (R : H →L[ℝ] H) (hsa : IsSelfAdjoint R)
    (hR : 0 < ‖R‖) : ‖R‖ ∈ spectrum ℝ R ∨ -‖R‖ ∈ spectrum ℝ R := by
  by_contra hnone
  rw [not_or] at hnone
  have hu1 : IsUnit (‖R‖ • (1 : H →L[ℝ] H) - R) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnone.1
  have hu2 : IsUnit ((-‖R‖) • (1 : H →L[ℝ] H) - R) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnone.2
  let S : H →L[ℝ] H := (‖R‖ • (1 : H →L[ℝ] H) - R) * ((-‖R‖) • (1 : H →L[ℝ] H) - R)
  have huS : IsUnit S := hu1.mul hu2
  obtain ⟨uS, huS_eq⟩ := huS
  let U : H →L[ℝ] H := ↑uS⁻¹
  have hS_formula : ∀ x : H, S x = R (R x) - (‖R‖ ^ 2) • x := fun x => by
    have h1 : S x = (‖R‖ • (1 : H →L[ℝ] H) - R) ((-‖R‖) • x - R x) := rfl
    have h2 : ∀ v : H, (‖R‖ • (1 : H →L[ℝ] H) - R) v = ‖R‖ • v - R v := fun _ => rfl
    rw [h1, h2, map_sub, map_smul, smul_sub, smul_smul]
    module
  have hsym : ∀ x y : H, inner ℝ (R x) y = inner ℝ x (R y) :=
    fun x y => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa x y
  have hlow : ∀ x : H, ‖x‖ ≤ (‖U‖ + 1) * ‖S x‖ := fun x => by
    have hinv : U (S x) = x := by
      have h1 : (U * S) x = x := by
        dsimp [U]; rw [← huS_eq, Units.inv_mul]; rfl
      exact h1
    calc ‖x‖ = ‖U (S x)‖ := by rw [hinv]
      _ ≤ ‖U‖ * ‖S x‖ := U.le_opNorm (S x)
      _ ≤ (‖U‖ + 1) * ‖S x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hc_pos : 0 < 1 / (‖U‖ + 1) := by positivity
  have hS_unit_bnd : ∀ y : H, ‖y‖ = 1 →
      (1 / (‖U‖ + 1)) ^ 2 ≤ ‖R‖ ^ 2 * (‖R‖ ^ 2 - ‖R y‖ ^ 2) := by
    intro y hy
    have hSy_sq : ‖S y‖ ^ 2 =
        ‖R (R y)‖ ^ 2 - 2 * ‖R‖ ^ 2 * inner ℝ (R (R y)) y + ‖R‖ ^ 4 * ‖y‖ ^ 2 := by
      rw [hS_formula y, norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (sq_nonneg _)]
      ring
    have hinner_eq : inner ℝ (R (R y)) y = ‖R y‖ ^ 2 := by
      rw [hsym (R y) y, real_inner_self_eq_norm_sq]
    have hRRy_le : ‖R (R y)‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖R y‖ ^ 2 := by
      have h1 := R.le_opNorm (R y)
      nlinarith [norm_nonneg (R (R y)), norm_nonneg R, norm_nonneg (R y)]
    have hSy_le : ‖S y‖ ^ 2 ≤ ‖R‖ ^ 2 * (‖R‖ ^ 2 - ‖R y‖ ^ 2) := by
      rw [hinner_eq, hy, one_pow, mul_one] at hSy_sq
      nlinarith
    have hlow_y := hlow y
    rw [hy] at hlow_y
    have hdiv : 1 / (‖U‖ + 1) ≤ ‖S y‖ := (div_le_iff₀' (by positivity : 0 < ‖U‖ + 1)).mpr hlow_y
    have hsq : (1 / (‖U‖ + 1)) ^ 2 ≤ ‖S y‖ ^ 2 := pow_le_pow_left₀ hc_pos.le hdiv 2
    exact hsq.trans hSy_le
  let eps : ℝ := (1 / (‖U‖ + 1)) ^ 2 / (2 * ‖R‖ ^ 2)
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  let δ : ℝ := min (‖R‖ / 2) (eps / (2 * ‖R‖))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos heps_pos (mul_pos two_pos hR))
  have hR_sub_pos : 0 < ‖R‖ - δ := by linarith [min_le_left (‖R‖ / 2) (eps / (2 * ‖R‖))]
  have hlt : ∃ x : H, ‖x‖ ≤ 1 ∧ ‖R‖ - δ < ‖R x‖ := by
    by_contra hno
    push Not at hno
    have hbnd : ‖R‖ ≤ ‖R‖ - δ :=
      ContinuousLinearMap.opNorm_le_bound R hR_sub_pos.le fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
          have hstep := hno (‖x‖⁻¹ • x) hunit
          rw [map_smul, norm_smul, norm_inv, norm_norm] at hstep
          have hmul := mul_le_mul_of_nonneg_left hstep hx_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul, mul_comm ‖x‖ _] at hmul
          exact hmul
    linarith
  obtain ⟨x, hx1, hRx⟩ := hlt
  have hx0 : x ≠ 0 := by
    intro hz
    subst hz
    simp only [map_zero, norm_zero] at hRx
    linarith
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let y : H := ‖x‖⁻¹ • x
  have hy_norm : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
  have hRy_gt : ‖R‖ - δ < ‖R y‖ := by
    dsimp [y]
    rw [map_smul, norm_smul, norm_inv, norm_norm]
    have h1le : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hx_pos).mpr hx1
    have hle : ‖R x‖ ≤ ‖x‖⁻¹ * ‖R x‖ := le_mul_of_one_le_left (norm_nonneg _) h1le
    exact lt_of_lt_of_le hRx hle
  have hRy_le : ‖R y‖ ≤ ‖R‖ := by
    calc ‖R y‖ ≤ ‖R‖ * ‖y‖ := R.le_opNorm y
      _ = ‖R‖ := by rw [hy_norm, mul_one]
  have hdiff_lt : ‖R‖ ^ 2 - ‖R y‖ ^ 2 < 2 * ‖R‖ * δ := by
    nlinarith [mul_lt_mul_of_pos_left (show ‖R‖ - ‖R y‖ < δ by linarith) (show 0 < 2 * ‖R‖ by linarith)]
  have hδ_le_eps : δ ≤ eps / (2 * ‖R‖) := min_le_right _ _
  have h2Rδ : 2 * ‖R‖ * δ ≤ eps := by
    have := mul_le_mul_of_nonneg_left hδ_le_eps (show 0 ≤ 2 * ‖R‖ by linarith)
    have h2R_ne : 2 * ‖R‖ ≠ 0 := by linarith
    rwa [mul_div_cancel₀ _ h2R_ne] at this
  have hR2_diff : ‖R‖ ^ 2 * (‖R‖ ^ 2 - ‖R y‖ ^ 2) < ‖R‖ ^ 2 * eps :=
    mul_lt_mul_of_pos_left (hdiff_lt.trans_le h2Rδ) (sq_pos_of_pos hR)
  have hR2_eps : ‖R‖ ^ 2 * eps = (1 / (‖U‖ + 1)) ^ 2 / 2 := by
    dsimp [eps]
    have hR2_ne : ‖R‖ ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
    field_simp [hR2_ne]
  have hcontra := hS_unit_bnd y hy_norm
  linarith [sq_pos_of_pos hc_pos]

private lemma inv_mem_spectrum_shift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : H →L[ℝ] H) {γ μ : ℝ} (hγ : 0 < γ)
    (hspec : spectrum ℝ L ⊆ {0} ∪ Set.Ici γ)
    (uT : (H →L[ℝ] H)ˣ) (huT_eq : ↑uT = L - (γ / 2) • (1 : H →L[ℝ] H))
    (hμ : μ ∈ spectrum ℝ (↑uT⁻¹ : H →L[ℝ] H)) : |μ| ≤ 2 / γ := by
  let T : H →L[ℝ] H := L - (γ / 2) • (1 : H →L[ℝ] H)
  let R : H →L[ℝ] H := ↑uT⁻¹
  by_cases hμ0 : μ = 0
  · subst hμ0; rw [abs_zero]; positivity
  · have hmemL : γ / 2 + μ⁻¹ ∈ spectrum ℝ L := by
      by_contra hnot
      have hU1 : IsUnit ((γ / 2 + μ⁻¹) • (1 : H →L[ℝ] H) - L) := by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
      have hRT : R * T = 1 := by
        change ↑uT⁻¹ * (L - (γ / 2) • (1 : H →L[ℝ] H)) = 1
        rw [← huT_eq, Units.inv_mul]
      have hfact : (γ / 2 + μ⁻¹) • (1 : H →L[ℝ] H) - L =
          (-(μ⁻¹)) • ((μ • (1 : H →L[ℝ] H) - R) * T) := by
        ext x
        have hRTx : R (T x) = x := by
          have h1 : (R * T) x = x := by rw [hRT]; rfl
          exact h1
        have hlhs : ((γ / 2 + μ⁻¹) • (1 : H →L[ℝ] H) - L) x = (γ / 2 + μ⁻¹) • x - L x := rfl
        have hrhs1 : (-(μ⁻¹) • ((μ • (1 : H →L[ℝ] H) - R) * T)) x =
            (-(μ⁻¹)) • (μ • (T x) - R (T x)) := rfl
        have hTx : T x = L x - (γ / 2) • x := rfl
        rw [hlhs, hrhs1, hRTx, hTx, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hμ0, neg_one_smul]
        module
      have hU2 : IsUnit ((μ • (1 : H →L[ℝ] H) - R) * T) := by
        have hscaled : (μ • (1 : H →L[ℝ] H) - R) * T =
            (Units.mk0 (-μ) (neg_ne_zero.mpr hμ0)) • ((γ / 2 + μ⁻¹) • (1 : H →L[ℝ] H) - L) := by
          rw [hfact]
          change _ = (-μ) • ((-(μ⁻¹)) • ((μ • (1 : H →L[ℝ] H) - R) * T))
          rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hμ0, one_smul]
        rw [hscaled]
        exact hU1.smul (Units.mk0 (-μ) (neg_ne_zero.mpr hμ0))
      have hU3 : IsUnit (μ • (1 : H →L[ℝ] H) - R) := by
        have hprod : μ • (1 : H →L[ℝ] H) - R = ((μ • (1 : H →L[ℝ] H) - R) * T) * R := by
          have hTR : T * R = 1 := by
            change (L - (γ / 2) • (1 : H →L[ℝ] H)) * ↑uT⁻¹ = 1
            rw [← huT_eq, Units.mul_inv]
          rw [mul_assoc, hTR, mul_one]
        rw [hprod]
        exact hU2.mul uT⁻¹.isUnit
      apply hμ
      change IsUnit (algebraMap ℝ (H →L[ℝ] H) μ - R)
      rw [Algebra.algebraMap_eq_smul_one]
      exact hU3
    rcases hspec hmemL with hzero | hge
    · have hzero' : γ / 2 + μ⁻¹ = 0 := hzero
      have hinv : μ⁻¹ = -(γ / 2) := by linarith
      have hμ_eq : μ = -(2 / γ) := by
        calc μ = (μ⁻¹)⁻¹ := (inv_inv μ).symm
          _ = (-(γ / 2))⁻¹ := by rw [hinv]
          _ = -(2 / γ) := by rw [inv_neg]; field_simp [hγ.ne']
      rw [hμ_eq, abs_neg, abs_of_pos (by positivity)]
    · have hge' : γ ≤ γ / 2 + μ⁻¹ := hge
      have hinv_ge : γ / 2 ≤ μ⁻¹ := by linarith
      have hμ_pos : 0 < μ := inv_pos.mp (by linarith)
      have hμ_le : μ ≤ 2 / γ := by
        calc μ = (μ⁻¹)⁻¹ := (inv_inv μ).symm
          _ ≤ (γ / 2)⁻¹ := (inv_anti₀ (by linarith) hinv_ge)
          _ = 2 / γ := by field_simp [hγ.ne']
      rw [abs_of_pos hμ_pos]
      exact hμ_le

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : H →L[ℝ] H) (hsa : IsSelfAdjoint L) (hpos : ∀ f, 0 ≤ inner ℝ f (L f))
    {γ : ℝ} (hγ : 0 < γ) :
    List.TFAE [spectrum ℝ L ⊆ {0} ∪ Set.Ici γ,
      ∀ f, γ * ‖(LinearMap.ker L.toLinearMap)ᗮ.starProjection f‖ ^ 2 ≤ inner ℝ f (L f),
      ∀ f, γ * inner ℝ f (L f) ≤ ‖L f‖ ^ 2] := by
  have hsym : ∀ x y : H, inner ℝ (L x) y = inner ℝ x (L y) :=
    fun x y => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa x y
  tfae_have 1 → 3 := by
    intro hspec
    have hnot : γ / 2 ∉ spectrum ℝ L := by
      intro hmem
      rcases hspec hmem with h0 | hge
      · have h0' : γ / 2 = 0 := h0; linarith
      · have hge' : γ ≤ γ / 2 := hge; linarith
    have hu_sub : IsUnit ((γ / 2) • (1 : H →L[ℝ] H) - L) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
    let T : H →L[ℝ] H := L - (γ / 2) • (1 : H →L[ℝ] H)
    have hT_eq : T = -((γ / 2) • (1 : H →L[ℝ] H) - L) := by dsimp [T]; abel
    have huT : IsUnit T := hT_eq ▸ hu_sub.neg
    obtain ⟨uT, huT_eq⟩ := huT
    let R : H →L[ℝ] H := ↑uT⁻¹
    have hsa_T : IsSelfAdjoint T := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change inner ℝ (L x - (γ / 2) • x) y = inner ℝ x (L y - (γ / 2) • y)
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hsym x y]
    have hsa_R : IsSelfAdjoint R := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      have hx : T (R x) = x := by
        have h1 : (T * R) x = x := by dsimp [R]; rw [← huT_eq, Units.mul_inv]; rfl
        exact h1
      have hy : T (R y) = y := by
        have h1 : (T * R) y = y := by dsimp [R]; rw [← huT_eq, Units.mul_inv]; rfl
        exact h1
      calc inner ℝ (R x) y = inner ℝ (R x) (T (R y)) := by rw [hy]
        _ = inner ℝ (T (R x)) (R y) :=
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa_T (R x) (R y)).symm
        _ = inner ℝ x (R y) := by rw [hx]
    have hR_norm : ‖R‖ ≤ 2 / γ := by
      rcases eq_or_lt_of_le (norm_nonneg R) with h0 | hposR
      · rw [← h0]; positivity
      · rcases norm_or_neg_norm_mem_spectrum_of_selfAdjoint R hsa_R hposR with hm | hm
        · have habs := inv_mem_spectrum_shift L hγ hspec uT huT_eq hm
          rwa [abs_of_pos hposR] at habs
        · have habs := inv_mem_spectrum_shift L hγ hspec uT huT_eq hm
          rwa [abs_neg, abs_of_pos hposR] at habs
    intro f
    have hRf : R (T f) = f := by
      have h1 : (R * T) f = f := by dsimp [R]; rw [← huT_eq, Units.inv_mul]; rfl
      exact h1
    have hfle : ‖f‖ ≤ (2 / γ) * ‖T f‖ := by
      calc ‖f‖ = ‖R (T f)‖ := by rw [hRf]
        _ ≤ ‖R‖ * ‖T f‖ := R.le_opNorm (T f)
        _ ≤ (2 / γ) * ‖T f‖ := mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _)
    have hmul : (γ / 2) * ‖f‖ ≤ ‖T f‖ := by
      have h1 := mul_le_mul_of_nonneg_left hfle (by linarith : 0 ≤ γ / 2)
      have h2 : (γ / 2) * (2 / γ) = 1 := by field_simp [hγ.ne']
      rwa [← mul_assoc, h2, one_mul] at h1
    have hsq : ((γ / 2) * ‖f‖) ^ 2 ≤ ‖T f‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    have hTf_sq : ‖T f‖ ^ 2 = ‖L f‖ ^ 2 - γ * inner ℝ f (L f) + (γ / 2) ^ 2 * ‖f‖ ^ 2 := by
      change ‖L f - (γ / 2) • f‖ ^ 2 = _
      rw [norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by linarith : 0 ≤ γ / 2), real_inner_comm]
      ring
    nlinarith
  tfae_have 3 → 1 := by
    intro h3 μ hμ
    by_contra hnot
    have hμ_ne : μ ≠ 0 := fun hz => hnot (Or.inl hz)
    have hμ_lt : μ < γ := lt_of_not_ge fun hge => hnot (Or.inr hge)
    let T : H →L[ℝ] H := L - μ • (1 : H →L[ℝ] H)
    have hsa_T : IsSelfAdjoint T := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change inner ℝ (L x - μ • x) y = inner ℝ x (L y - μ • y)
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hsym x y]
    have hlow : ∃ c : ℝ, 0 < c ∧ ∀ f : H, c * ‖f‖ ≤ ‖T f‖ := by
      have hTf_sq : ∀ f : H, ‖T f‖ ^ 2 =
          ‖L f‖ ^ 2 - 2 * μ * inner ℝ f (L f) + μ ^ 2 * ‖f‖ ^ 2 := fun f => by
        change ‖L f - μ • f‖ ^ 2 = _
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, real_inner_comm,
          mul_pow, sq_abs]
        ring
      rcases lt_or_gt_of_ne hμ_ne with hneg | hposμ
      · refine ⟨-μ, neg_pos.mpr hneg, fun f => ?_⟩
        have hsq : (-μ * ‖f‖) ^ 2 ≤ ‖T f‖ ^ 2 := by
          rw [hTf_sq f]
          have h1 : 0 ≤ (-2 * μ) * inner ℝ f (L f) := mul_nonneg (by linarith) (hpos f)
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
      · by_cases hhalf : μ ≤ γ / 2
        · refine ⟨μ, hposμ, fun f => ?_⟩
          have hsq : (μ * ‖f‖) ^ 2 ≤ ‖T f‖ ^ 2 := by
            rw [hTf_sq f]
            have h1 := h3 f
            have h2 : 0 ≤ (γ - 2 * μ) * inner ℝ f (L f) := mul_nonneg (by linarith) (hpos f)
            nlinarith
          exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
        · have hgt_half : γ / 2 < μ := lt_of_not_ge hhalf
          refine ⟨γ - μ, sub_pos.mpr hμ_lt, fun f => ?_⟩
          have hsq : ((γ - μ) * ‖f‖) ^ 2 ≤ ‖T f‖ ^ 2 := by
            have hid : ‖T f‖ ^ 2 - (γ - μ) ^ 2 * ‖f‖ ^ 2 =
                (2 - 2 * μ / γ) * (‖L f‖ ^ 2 - γ * inner ℝ f (L f)) +
                  (2 * μ / γ - 1) * ‖L f - γ • f‖ ^ 2 := by
              have hLγ : ‖L f - γ • f‖ ^ 2 =
                  ‖L f‖ ^ 2 - 2 * γ * inner ℝ f (L f) + γ ^ 2 * ‖f‖ ^ 2 := by
                rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le,
                  real_inner_comm]
                ring
              rw [hTf_sq f, hLγ]
              field_simp [hγ.ne']
              ring
            have ha : 0 ≤ 2 - 2 * μ / γ := by
              have : 2 * μ / γ < 2 := by rw [div_lt_iff₀ hγ]; linarith
              linarith
            have hb : 0 ≤ 2 * μ / γ - 1 := by
              have : 1 < 2 * μ / γ := by rw [lt_div_iff₀ hγ]; linarith
              linarith
            have hnonneg : 0 ≤ (2 - 2 * μ / γ) * (‖L f‖ ^ 2 - γ * inner ℝ f (L f)) +
                (2 * μ / γ - 1) * ‖L f - γ • f‖ ^ 2 :=
              add_nonneg (mul_nonneg ha (by linarith [h3 f])) (mul_nonneg hb (sq_nonneg _))
            nlinarith
          exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    obtain ⟨c, hc, hb⟩ := hlow
    have huT : IsUnit T := isUnit_of_selfAdjoint_bounded_below T hsa_T hc hb
    have hunit : IsUnit (μ • (1 : H →L[ℝ] H) - L) := by
      have hneg : μ • (1 : H →L[ℝ] H) - L = -T := by dsimp [T]; abel
      rw [hneg]
      exact huT.neg
    apply hμ
    change IsUnit (algebraMap ℝ (H →L[ℝ] H) μ - L)
    rw [Algebra.algebraMap_eq_smul_one]
    exact hunit
  tfae_have 2 → 3 := by
    intro h2 f
    let u : H := (LinearMap.ker L.toLinearMap)ᗮ.starProjection f
    let w : H := f - u
    have hw_mem : w ∈ ((LinearMap.ker L.toLinearMap)ᗮ)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal f
    have hLw0 : L w = 0 := by
      have hrange : ∀ y : H, L y ∈ (LinearMap.ker L.toLinearMap)ᗮ := fun y z hz => by
        change L z = 0 at hz
        rw [← hsym z y, hz, inner_zero_left]
      have hself0 : inner ℝ (L w) (L w) = 0 := by
        rw [hsym w (L w), real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp hw_mem (L (L w)) (hrange (L w))
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((real_inner_self_eq_norm_sq (L w)).symm.trans hself0))
    have hinner_eq : inner ℝ f (L f) = inner ℝ u (L f) := by
      have hf : f = u + w := by dsimp [w]; abel
      have hwL : inner ℝ w (L f) = 0 := by rw [← hsym w f, hLw0, inner_zero_left]
      calc inner ℝ f (L f) = inner ℝ (u + w) (L f) := by nth_rw 1 [hf]
        _ = inner ℝ u (L f) + inner ℝ w (L f) := inner_add_left u w (L f)
        _ = inner ℝ u (L f) := by rw [hwL, add_zero]
    have hcs : inner ℝ f (L f) ≤ ‖u‖ * ‖L f‖ := by
      rw [hinner_eq]
      exact real_inner_le_norm u (L f)
    have hsq_le : (inner ℝ f (L f)) ^ 2 ≤ ‖u‖ ^ 2 * ‖L f‖ ^ 2 := by
      have hnn := hpos f
      nlinarith
    rcases eq_or_lt_of_le (hpos f) with h0 | hposf
    · rw [← h0, mul_zero]; exact sq_nonneg _
    · have h2f : γ * ‖u‖ ^ 2 ≤ inner ℝ f (L f) := h2 f
      have hmul : γ * (inner ℝ f (L f)) ^ 2 ≤ (γ * ‖u‖ ^ 2) * ‖L f‖ ^ 2 := by
        calc γ * (inner ℝ f (L f)) ^ 2
            ≤ γ * (‖u‖ ^ 2 * ‖L f‖ ^ 2) := mul_le_mul_of_nonneg_left hsq_le hγ.le
          _ = (γ * ‖u‖ ^ 2) * ‖L f‖ ^ 2 := by ring
      have hmul2 : γ * (inner ℝ f (L f)) ^ 2 ≤ inner ℝ f (L f) * ‖L f‖ ^ 2 :=
        hmul.trans (mul_le_mul_of_nonneg_right h2f (sq_nonneg _))
      nlinarith
  tfae_have 3 → 2 := by
    intro h3 f
    have hrange_bnd : ∀ x : H, γ * ‖L x‖ ^ 2 ≤ inner ℝ (L x) (L (L x)) := fun x => by
      have hquad : ∀ t : ℝ, 0 ≤ inner ℝ x (L x) + 2 * t * ‖L x‖ ^ 2 +
          t ^ 2 * inner ℝ (L x) (L (L x)) := fun t => by
        have hp := hpos (x + t • L x)
        have hexp : inner ℝ (x + t • L x) (L (x + t • L x)) =
            inner ℝ x (L x) + 2 * t * ‖L x‖ ^ 2 + t ^ 2 * inner ℝ (L x) (L (L x)) := by
          rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            starRingEnd_apply, star_trivial]
          have hcross : inner ℝ x (L (L x)) = ‖L x‖ ^ 2 := by
            rw [← hsym x (L x), real_inner_self_eq_norm_sq]
          have hsymL : inner ℝ (L x) (L x) = ‖L x‖ ^ 2 := real_inner_self_eq_norm_sq (L x)
          rw [hcross, hsymL]
          ring
        linarith
      have hdisc : (‖L x‖ ^ 2) ^ 2 ≤ inner ℝ x (L x) * inner ℝ (L x) (L (L x)) := by
        by_cases hA : inner ℝ (L x) (L (L x)) = 0
        · have hl2 : ‖L x‖ ^ 2 = 0 := by
            by_contra hne
            have hne' : ‖L x‖ ≠ 0 := fun h => hne (by simp [h])
            have hp := hquad (-((inner ℝ x (L x) + 1) / (2 * ‖L x‖ ^ 2)))
            rw [hA, mul_zero, add_zero] at hp
            have : 2 * (-((inner ℝ x (L x) + 1) / (2 * ‖L x‖ ^ 2))) * ‖L x‖ ^ 2 =
                -(inner ℝ x (L x) + 1) := by field_simp [hne']
            linarith
          rw [hl2, zero_pow two_ne_zero, hA, mul_zero]
        · have hA_pos : 0 < inner ℝ (L x) (L (L x)) :=
            lt_of_le_of_ne (hpos (L x)) (Ne.symm hA)
          have hval := hquad (-(‖L x‖ ^ 2 / inner ℝ (L x) (L (L x))))
          have h1 : inner ℝ x (L x) +
              2 * (-(‖L x‖ ^ 2 / inner ℝ (L x) (L (L x)))) * ‖L x‖ ^ 2 +
              (-(‖L x‖ ^ 2 / inner ℝ (L x) (L (L x)))) ^ 2 * inner ℝ (L x) (L (L x)) =
              inner ℝ x (L x) - (‖L x‖ ^ 2) ^ 2 / inner ℝ (L x) (L (L x)) := by
            field_simp [hA_pos.ne']; ring
          rw [h1] at hval
          have hle : (‖L x‖ ^ 2) ^ 2 / inner ℝ (L x) (L (L x)) ≤ inner ℝ x (L x) := by linarith
          exact (div_le_iff₀ hA_pos).mp hle
      rcases eq_or_lt_of_le (sq_nonneg ‖L x‖) with h0 | hposLx
      · rw [← h0, mul_zero]; exact hpos (L x)
      · have hmul : γ * (‖L x‖ ^ 2) ^ 2 ≤ ‖L x‖ ^ 2 * inner ℝ (L x) (L (L x)) := by
          calc γ * (‖L x‖ ^ 2) ^ 2
              ≤ γ * (inner ℝ x (L x) * inner ℝ (L x) (L (L x))) :=
                mul_le_mul_of_nonneg_left hdisc hγ.le
            _ = (γ * inner ℝ x (L x)) * inner ℝ (L x) (L (L x)) := by ring
            _ ≤ ‖L x‖ ^ 2 * inner ℝ (L x) (L (L x)) :=
                mul_le_mul_of_nonneg_right (h3 x) (hpos (L x))
        nlinarith
    have hcl_bnd : ∀ y ∈ L.range.topologicalClosure, γ * ‖y‖ ^ 2 ≤ inner ℝ y (L y) := by
      intro y hy
      have hset : y ∈ closure (L.range : Set H) := hy
      have hclosed_set : IsClosed {z : H | γ * ‖z‖ ^ 2 ≤ inner ℝ z (L z)} :=
        isClosed_le (continuous_const.mul (continuous_norm.pow 2))
          (continuous_id.inner L.continuous)
      exact (hclosed_set.closure_subset_iff.mpr fun z hz => by
        rcases hz with ⟨x, rfl⟩; exact hrange_bnd x) hset
    let u : H := (LinearMap.ker L.toLinearMap)ᗮ.starProjection f
    have hu_mem : u ∈ L.range.topologicalClosure := by
      have horth : (LinearMap.ker L.toLinearMap)ᗮ = L.range.topologicalClosure := by
        have h1 := ContinuousLinearMap.orthogonal_ker L
        rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa] at h1
        exact h1
      rw [← horth]
      exact Submodule.starProjection_apply_mem _ f
    have hinner_eq : inner ℝ u (L u) = inner ℝ f (L f) := by
      let w : H := f - u
      have hw_mem : w ∈ ((LinearMap.ker L.toLinearMap)ᗮ)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal f
      have hLw0 : L w = 0 := by
        have hrange : ∀ y : H, L y ∈ (LinearMap.ker L.toLinearMap)ᗮ := fun y z hz => by
          change L z = 0 at hz
          rw [← hsym z y, hz, inner_zero_left]
        have hself0 : inner ℝ (L w) (L w) = 0 := by
          rw [hsym w (L w), real_inner_comm]
          exact (Submodule.mem_orthogonal _ _).mp hw_mem (L (L w)) (hrange (L w))
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((real_inner_self_eq_norm_sq (L w)).symm.trans hself0))
      have hf : f = u + w := by dsimp [w]; abel
      have huLw : L u = L f := by rw [hf, map_add, hLw0, add_zero]
      have hwL : inner ℝ w (L f) = 0 := by rw [← hsym w f, hLw0, inner_zero_left]
      calc inner ℝ u (L u) = inner ℝ u (L f) := by rw [huLw]
        _ = inner ℝ u (L f) + inner ℝ w (L f) := by rw [hwL, add_zero]
        _ = inner ℝ (u + w) (L f) := (inner_add_left u w (L f)).symm
        _ = inner ℝ f (L f) := by rw [← hf]
    calc γ * ‖u‖ ^ 2 ≤ inner ℝ u (L u) := hcl_bnd u hu_mem
      _ = inner ℝ f (L f) := hinner_eq
  tfae_finish
