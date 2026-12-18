-- Prove2me | solution 1 for GaussFlowTest.theorem_D_15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:59:24.644131+00:00
-- url     : https://prove2.me/submissions/1a822caf-67b2-4332-adcd-7d36be005424
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Theorems.hex_bc.hex_5e.Thm_GaussFlowTest_lemma_D_14

namespace W3D15

open GaussFlowTest GaussTesting GaussTesting.Supplement FermiCap.Gaussian

section Hel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem re_inner_self' (x : E) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  have := @inner_self_eq_norm_sq ℂ _ _ _ _ x
  simpa using this

/-- polarization bound for an effect -/
theorem polar_le (T : E →L[ℂ] E) (hT0 : T.IsPositive) (hT1 : (1 - T).IsPositive) (p q : E) :
    4 * (inner ℂ p (T q)).re ≤ ‖p + q‖ ^ 2 := by
  have hsym : ∀ u v : E, inner ℂ (T u) v = inner ℂ u (T v) := hT0.isSymmetric
  have h1 : 0 ≤ (inner ℂ (p - q) (T (p - q))).re := hT0.re_inner_nonneg_right _
  have h2 : 0 ≤ (inner ℂ (p + q) ((1 - T) (p + q))).re := hT1.re_inner_nonneg_right _
  have h3 : (inner ℂ (p + q) ((1 - T) (p + q))).re =
      ‖p + q‖ ^ 2 - (inner ℂ (p + q) (T (p + q))).re := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
      Complex.sub_re, re_inner_self']
  have h4 : (inner ℂ q (T p)).re = (inner ℂ p (T q)).re := by
    rw [← hsym, ← inner_conj_symm, Complex.conj_re]
  have h5 : (inner ℂ (p + q) (T (p + q))).re - (inner ℂ (p - q) (T (p - q))).re =
      4 * (inner ℂ p (T q)).re := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Complex.add_re, Complex.sub_re]
    rw [h4]
    ring
  linarith

/-- Helstrom-type bound for pure states with a real overlap -/
theorem helstrom (T : E →L[ℂ] E) (hT0 : T.IsPositive) (hT1 : (1 - T).IsPositive) (x y : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (f : ℝ) (hf : inner ℂ x y = (f : ℂ)) :
    (inner ℂ x (T x)).re - (inner ℂ y (T y)).re ≤ Real.sqrt (1 - f ^ 2) := by
  have hsym : ∀ u v : E, inner ℂ (T u) v = inner ℂ u (T v) := hT0.isSymmetric
  have hyx : inner ℂ y x = (f : ℂ) := by rw [← inner_conj_symm, hf, Complex.conj_ofReal]
  set u := x - y with hu
  set v := x + y with hv
  have hD : (inner ℂ x (T x)).re - (inner ℂ y (T y)).re = (inner ℂ u (T v)).re := by
    have h4 : (inner ℂ y (T x)).re = (inner ℂ x (T y)).re := by
      rw [← hsym, ← inner_conj_symm, Complex.conj_re]
    simp only [hu, hv, map_add, inner_sub_left, inner_add_right, Complex.sub_re, Complex.add_re]
    rw [h4]
    ring
  have hu2 : ‖u‖ ^ 2 = 2 - 2 * f := by
    rw [← re_inner_self', hu, inner_sub_left, inner_sub_right, inner_sub_right, hf, hyx]
    simp only [Complex.sub_re, re_inner_self', hx, hy, Complex.ofReal_re]
    ring
  have hv2 : ‖v‖ ^ 2 = 2 + 2 * f := by
    rw [← re_inner_self', hv, inner_add_left, inner_add_right, inner_add_right, hf, hyx]
    simp only [Complex.add_re, re_inner_self', hx, hy, Complex.ofReal_re]
    ring
  have huv : (inner ℂ u v).re = 0 := by
    rw [hu, hv, inner_sub_left, inner_add_right, inner_add_right, hf, hyx]
    simp only [Complex.sub_re, Complex.add_re, re_inner_self', hx, hy, Complex.ofReal_re]
    ring
  -- the scaled bound
  have hscale : ∀ r : ℝ, r ≠ 0 →
      4 * (inner ℂ u (T v)).re ≤ r ^ 2 * (2 - 2 * f) + (r⁻¹) ^ 2 * (2 + 2 * f) := by
    intro r hr
    have h := polar_le T hT0 hT1 ((r : ℂ) • u) (((r⁻¹ : ℝ) : ℂ) • v)
    have e1 : (inner ℂ ((r : ℂ) • u) (T (((r⁻¹ : ℝ) : ℂ) • v))).re = (inner ℂ u (T v)).re := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hr, Complex.ofReal_one, one_mul]
    have e2 : ‖(r : ℂ) • u + ((r⁻¹ : ℝ) : ℂ) • v‖ ^ 2 = r ^ 2 * (2 - 2 * f) + (r⁻¹) ^ 2 * (2 + 2 * f) := by
      rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        hu2, hv2]
      have : RCLike.re (((r * r⁻¹ : ℝ) : ℂ) * inner ℂ u v) = (r * r⁻¹) * (inner ℂ u v).re :=
        Complex.re_ofReal_mul _ _
      rw [this, huv]
      ring
    rw [e1] at h
    rw [← e2]
    exact h
  rw [hD]
  have hf1 : f ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) x y
    rw [hf, hx, hy, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [le_abs_self f]
  have hfm1 : -1 ≤ f := by
    have := norm_inner_le_norm (𝕜 := ℂ) x y
    rw [hf, hx, hy, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [neg_abs_le f]
  rcases eq_or_lt_of_le hf1 with hfe | hflt
  · -- f = 1: u = 0
    have hu0 : u = 0 := by
      have : ‖u‖ ^ 2 = 0 := by rw [hu2, hfe]; ring
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
    rw [hu0, inner_zero_left, Complex.zero_re]
    exact Real.sqrt_nonneg _
  · rcases eq_or_lt_of_le hfm1 with hfe' | hflt'
    · -- f = -1: v = 0
      have hv0 : v = 0 := by
        have : ‖v‖ ^ 2 = 0 := by rw [hv2, ← hfe']; ring
        exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
      rw [hv0, map_zero, inner_zero_right, Complex.zero_re]
      exact Real.sqrt_nonneg _
    · -- choose r ^ 2 = √((1 + f) / (1 - f))
      have h1f : 0 < 1 - f := by linarith
      have h1f' : 0 < 1 + f := by linarith
      set s := Real.sqrt (1 - f ^ 2) with hs
      have hs0 : 0 < s := Real.sqrt_pos.2 (by nlinarith)
      have hs2 : s ^ 2 = 1 - f ^ 2 := Real.sq_sqrt (by nlinarith)
      set τ := s / (1 - f) with hτ
      have hτ0 : 0 < τ := div_pos hs0 h1f
      set r := Real.sqrt τ with hr
      have hr0 : 0 < r := Real.sqrt_pos.2 hτ0
      have hr2 : r ^ 2 = τ := Real.sq_sqrt hτ0.le
      have h := hscale r hr0.ne'
      have hri : (r⁻¹) ^ 2 = τ⁻¹ := by rw [inv_pow, hr2]
      rw [hr2, hri] at h
      have e3 : τ * (2 - 2 * f) = 2 * s := by
        rw [hτ]; field_simp
        all_goals ring
      have e4 : τ⁻¹ * (2 + 2 * f) = 2 * s := by
        rw [hτ, inv_div]
        field_simp
        all_goals nlinarith [hs2]
      linarith
end Hel

section TP
variable {ι : Type*}

theorem summable_norm_mul (f g : Ell2 ι) : Summable (fun i => ‖f i‖ * ‖g i‖) := by
  have hf := (memℓp_two_iff _).1 f.2
  have hg := (memℓp_two_iff _).1 g.2
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((hf.add hg).div_const 2)
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

theorem norm_inner_C (a b : ℂ) : ‖inner ℂ a b‖ = ‖a‖ * ‖b‖ := by
  rw [RCLike.inner_apply', norm_mul, RCLike.norm_conj]

theorem summable_inner_norm (f g : Ell2 ι) : Summable (fun i => ‖inner ℂ (f i) (g i)‖) := by
  refine (summable_norm_mul f g).congr (fun i => ?_)
  rw [norm_inner_C]

theorem prodVec_apply {k : ℕ} (us : Fin k → Ell2 ι) (x : Fin k → ι) :
    prodVec us x = ∏ j, us j (x j) := rfl

theorem inner_prodVec : ∀ (k : ℕ) (us vs : Fin k → Ell2 ι),
    inner ℂ (prodVec us) (prodVec vs) = ∏ c, inner ℂ (us c) (vs c)
  | 0, us, vs => by
    rw [lp.inner_eq_tsum]
    rw [tsum_eq_single (fun i : Fin 0 => i.elim0) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    simp [prodVec_apply]
  | k + 1, us, vs => by
    have ih := inner_prodVec k (fun c => us c.succ) (fun c => vs c.succ)
    rw [Fin.prod_univ_succ, ← ih]
    simp only [lp.inner_eq_tsum]
    rw [tsum_mul_tsum_of_summable_norm (summable_inner_norm _ _) (summable_inner_norm _ _),
      ← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).tsum_eq]
    congr 1
    ext ⟨y, x'⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, prodVec_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    simp only [RCLike.inner_apply', map_mul, map_prod]
    ring

theorem tpow_eq_prodVec (k : ℕ) (ψ : Ell2 ι) : tpow k ψ = prodVec (fun _ => ψ) := rfl

theorem inner_tpow (k : ℕ) (ψ φ : Ell2 ι) : inner ℂ (tpow k ψ) (tpow k φ) = (inner ℂ ψ φ) ^ k := by
  rw [tpow_eq_prodVec, tpow_eq_prodVec, inner_prodVec]
  simp

theorem norm_tpow (k : ℕ) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) : ‖tpow k ψ‖ = 1 := by
  have h := inner_tpow k ψ ψ
  have e1 : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [e1, one_pow] at h
  have h3 : ‖tpow k ψ‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h]; simp
  have h4 : 0 ≤ ‖tpow k ψ‖ := norm_nonneg _
  nlinarith

end TP

theorem cos_arcsin_sub (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.cos (Real.arcsin b - Real.arcsin a) =
      Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b := by
  rw [Real.cos_sub, Real.cos_arcsin, Real.cos_arcsin, Real.sin_arcsin (by linarith) hb1,
    Real.sin_arcsin (by linarith) ha1]
  ring

theorem G_bound (F b a : ℝ) (hFpos : 0 < F) (hF2le : F ^ 2 ≤ 1)
    (hF2 : 1 - F ^ 2 ≤ 1.21 * (b - a) ^ 2) (hba0 : 0 ≤ b - a) (hba1 : b - a ≤ 0.2) :
    -Real.log (F ^ 2) ≤ 3 * (b - a) ^ 2 := by
  have hF2pos : 0 < F ^ 2 := by positivity
  have hsq : (b - a) ^ 2 ≤ 0.2 ^ 2 := pow_le_pow_left₀ hba0 hba1 2
  have hF2half : 1 / 2 ≤ F ^ 2 := by linarith
  have h1 : -Real.log (F ^ 2) = Real.log ((F ^ 2)⁻¹) := by rw [Real.log_inv]
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hF2pos)
  have h3 : (F ^ 2)⁻¹ - 1 ≤ 2 * (1 - F ^ 2) := by
    rw [inv_eq_one_div, div_sub_one hF2pos.ne', div_le_iff₀ hF2pos]
    have := mul_nonneg (sub_nonneg.2 hF2le) (show (0 : ℝ) ≤ 2 * F ^ 2 - 1 by linarith)
    nlinarith [this]
  rw [h1]
  have h4 : 2 * (1 - F ^ 2) ≤ 2 * (1.21 * (b - a) ^ 2) := by linarith
  have h5 : 0 ≤ (b - a) ^ 2 := sq_nonneg _
  linarith

theorem info_lower (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    (1 / 12) * Real.log (1 / δ) ≤ Real.log (1 / (4 * δ * (1 - δ))) := by
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog2 := Real.log_two_lt_d9
  rcases le_or_gt δ (1 / 16) with hs | hl
  · have hA : Real.log (1 / δ) - Real.log 4 ≤ Real.log (1 / (4 * δ * (1 - δ))) := by
      have e1 : Real.log (1 / δ) - Real.log 4 = Real.log (1 / (4 * δ)) := by
        rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul (by norm_num) hδ0.ne']
        ring
      rw [e1]
      apply Real.log_le_log (by positivity)
      apply one_div_le_one_div_of_le (by nlinarith)
      nlinarith
    have hB : 2 * Real.log 4 ≤ Real.log (1 / δ) := by
      have : Real.log 16 ≤ Real.log (1 / δ) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
      have e : Real.log 16 = 2 * Real.log 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    linarith
  · have hA : (1 / 4 : ℝ) ≤ Real.log (1 / (4 * δ * (1 - δ))) := by
      have hpos : 0 < 4 * δ * (1 - δ) := by nlinarith
      have h43 : (4 / 3 : ℝ) ≤ 1 / (4 * δ * (1 - δ)) := by
        rw [le_div_iff₀ hpos]; nlinarith
      have h1 : Real.log (4 / 3) ≤ Real.log (1 / (4 * δ * (1 - δ))) :=
        Real.log_le_log (by norm_num) h43
      have h2 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
        have h7 := Real.add_one_le_exp (-(1 / 4 : ℝ))
        have h8 : Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 / 4) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hpos1 := Real.exp_pos (1 / 4 : ℝ)
        have h6 : Real.exp (1 / 4) ≤ 4 / 3 := by nlinarith
        have h5 : Real.log (Real.exp (1 / 4)) ≤ Real.log (4 / 3) :=
          Real.log_le_log hpos1 h6
        rwa [Real.log_exp] at h5
      linarith
    have hB : Real.log (1 / δ) ≤ 3 := by
      have : Real.log (1 / δ) ≤ Real.log 16 :=
        Real.log_le_log (by positivity) (by rw [div_le_iff₀ hδ0]; linarith)
      have e : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      linarith
    linarith

/-- the information-theoretic core of Theorem D.15 -/
theorem core_bound {ι : Type*} (S T : Set (Ell2 ι)) (a b δ : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1 / 5) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (N : ℕ)
    (E : Ell2 (Fin N → ι) →L[ℂ] Ell2 (Fin N → ι)) (hE : IsCopyTesterOn S T N E a b δ)
    (ψa ψb : Ell2 ι) (hψa : ‖ψa‖ = 1) (hψb : ‖ψb‖ = 1) (hSa : ψa ∈ S) (hSb : ψb ∈ S)
    (hda : distTo ψa T ≤ a) (hdb : b ≤ distTo ψb T)
    (hov : inner ℂ ψa ψb = ((Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b : ℝ) : ℂ)) :
    Real.log (1 / (4 * δ * (1 - δ))) ≤
        N * (-Real.log (Real.cos (Real.arcsin b - Real.arcsin a) ^ 2)) ∧
      (δ ≤ 1 / 4 → (1 / 36) * ((b - a) ^ 2)⁻¹ * Real.log (1 / δ) ≤ N) := by
  obtain ⟨hE0, hE1, hE2⟩ := hE
  have hacc_a : 1 - δ ≤ copyAccept E ψa := (hE2 ψa hψa hSa).1 hda
  have hacc_b : copyAccept E ψb ≤ δ := (hE2 ψb hψb hSb).2 hdb
  set p := Real.sqrt (1 - a ^ 2) with hp
  set r := Real.sqrt (1 - b ^ 2) with hr
  set F : ℝ := p * r + a * b with hF
  have hb1 : b ≤ 1 := by linarith
  have hp2 : p ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr2 : r ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr97 : (0.97 : ℝ) ≤ r := by nlinarith
  have hpr : r ≤ p := Real.sqrt_le_sqrt (by nlinarith)
  have hp1 : p ≤ 1 := by nlinarith
  have hcos : Real.cos (Real.arcsin b - Real.arcsin a) = F :=
    cos_arcsin_sub a b ha (by linarith) (by linarith) hb1
  have hlag : 1 - F ^ 2 = (b * p - a * r) ^ 2 := by
    have hone : (p ^ 2 + a ^ 2) * (r ^ 2 + b ^ 2) = 1 := by rw [hp2, hr2]; ring
    rw [hF]; linear_combination (-(1 : ℝ)) * hone
  have hdiff0 : 0 ≤ b * p - a * r := by
    have := mul_le_mul hab.le hpr hr0 (by linarith)
    linarith
  have hdiff : b * p - a * r ≤ 1.1 * (b - a) := by
    have h1 : (p - r) * (p + r) = (b - a) * (b + a) := by
      have : (p - r) * (p + r) = p ^ 2 - r ^ 2 := by ring
      rw [this, hp2, hr2]; ring
    have hsum_pos : 0 < p + r := by linarith
    have e : p - r = (b - a) * ((b + a) / (p + r)) := by
      rw [mul_div_assoc', eq_div_iff hsum_pos.ne']
      exact h1
    have hq : (b + a) / (p + r) ≤ 0.25 := by
      rw [div_le_iff₀ hsum_pos]; linarith
    have h2 : p - r ≤ (b - a) * 0.25 := by
      rw [e]; exact mul_le_mul_of_nonneg_left hq (by linarith)
    have e2 : b * p - a * r = (b - a) * p + a * (p - r) := by ring
    have t1 : (b - a) * p ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left hp1 (by linarith)
    have t2 : a * (p - r) ≤ a * ((b - a) * 0.25) := mul_le_mul_of_nonneg_left h2 ha
    have t3 : a * ((b - a) * 0.25) ≤ 0.05 * (b - a) := by
      have : a ≤ 0.2 := by linarith
      have hba : 0 ≤ b - a := by linarith
      nlinarith
    linarith
  have hF2 : 1 - F ^ 2 ≤ 1.21 * (b - a) ^ 2 := by
    rw [hlag]
    have := pow_le_pow_left₀ hdiff0 hdiff 2
    nlinarith
  have hFpos : 0 < F := by
    have : 0 < p * r := mul_pos (by linarith) (by linarith)
    have : 0 ≤ a * b := mul_nonneg ha (by linarith)
    rw [hF]; linarith
  have hF2le : F ^ 2 ≤ 1 := by
    have := sq_nonneg (b * p - a * r)
    linarith [hlag]
  have hF1 : F ≤ 1 := (pow_le_one_iff_of_nonneg hFpos.le (by norm_num : (2 : ℕ) ≠ 0)).1 hF2le
  -- the N-copy overlap
  have hovN : inner ℂ (tpow N ψa) (tpow N ψb) = ((F ^ N : ℝ) : ℂ) := by
    rw [inner_tpow, hov]; push_cast; ring
  have hhel := helstrom E hE0 hE1 (tpow N ψa) (tpow N ψb) (norm_tpow N ψa hψa)
    (norm_tpow N ψb hψb) (F ^ N) hovN
  have hca : copyAccept E ψa = (inner ℂ (tpow N ψa) (E (tpow N ψa))).re := rfl
  have hcb : copyAccept E ψb = (inner ℂ (tpow N ψb) (E (tpow N ψb))).re := rfl
  rw [← hca, ← hcb] at hhel
  have h12 : 1 - 2 * δ ≤ Real.sqrt (1 - (F ^ N) ^ 2) := by linarith
  have hsq : (1 - 2 * δ) ^ 2 ≤ 1 - (F ^ N) ^ 2 := by
    have h0 : 0 ≤ 1 - 2 * δ := by linarith
    have hnn : 0 ≤ 1 - (F ^ N) ^ 2 := by
      have h1 : (F ^ N) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg hFpos.le N) (pow_le_one₀ hFpos.le hF1)
      linarith
    calc (1 - 2 * δ) ^ 2 ≤ (Real.sqrt (1 - (F ^ N) ^ 2)) ^ 2 := pow_le_pow_left₀ h0 h12 2
      _ = 1 - (F ^ N) ^ 2 := Real.sq_sqrt hnn
  have hpowle : (F ^ 2) ^ N ≤ 4 * δ * (1 - δ) := by
    have : (F ^ 2) ^ N = (F ^ N) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have e : 1 - (1 - 2 * δ) ^ 2 = 4 * δ * (1 - δ) := by ring
    rw [this]; linarith
  have hFN0 : 0 < (F ^ 2) ^ N := pow_pos (by positivity) N
  have hlog1 : (N : ℝ) * Real.log (F ^ 2) ≤ Real.log (4 * δ * (1 - δ)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hFN0 hpowle
  have hL1 : Real.log (1 / (4 * δ * (1 - δ))) = - Real.log (4 * δ * (1 - δ)) := by
    rw [one_div, Real.log_inv]
  have part1 : Real.log (1 / (4 * δ * (1 - δ))) ≤
      N * (-Real.log (Real.cos (Real.arcsin b - Real.arcsin a) ^ 2)) := by
    rw [hcos, hL1]; linarith
  refine ⟨part1, fun hδ4 => ?_⟩
  have hG : -Real.log (F ^ 2) ≤ 3 * (b - a) ^ 2 :=
    G_bound F b a hFpos hF2le hF2 (by linarith) (by linarith)
  have hk : (1 / 12) * Real.log (1 / δ) ≤ Real.log (1 / (4 * δ * (1 - δ))) :=
    info_lower δ hδ0 hδ4
  have hba : 0 < (b - a) ^ 2 := by
    have : 0 < b - a := by linarith
    positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : (1 / 12) * Real.log (1 / δ) ≤ N * (3 * (b - a) ^ 2) := by
    have : (N : ℝ) * (-Real.log (F ^ 2)) ≤ N * (3 * (b - a) ^ 2) :=
      mul_le_mul_of_nonneg_left hG hN0
    rw [hcos] at part1
    linarith
  have e : (1 / 36) * ((b - a) ^ 2)⁻¹ * Real.log (1 / δ) =
      ((1 / 12) * Real.log (1 / δ)) / (3 * (b - a) ^ 2) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  exact key

/-! two-state vectors -/

theorem twoState_inner {ι : Type*} (φ ζ : Ell2 ι) (hφ : ‖φ‖ = 1) (hζ : ‖ζ‖ = 1)
    (h : inner ℂ φ ζ = 0) (a b : ℝ) :
    inner ℂ (twoState a φ ζ) (twoState b φ ζ) =
      ((Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b : ℝ) : ℂ) := by
  have h' : inner ℂ ζ φ = 0 := by rw [← inner_conj_symm, h, map_zero]
  have hφφ : inner ℂ φ φ = 1 := by rw [inner_self_eq_norm_sq_to_K, hφ]; simp
  have hζζ : inner ℂ ζ ζ = 1 := by rw [inner_self_eq_norm_sq_to_K, hζ]; simp
  simp only [twoState, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hφφ, hζζ, h, h', Complex.conj_ofReal]
  push_cast
  ring

theorem twoState_norm {ι : Type*} (φ ζ : Ell2 ι) (hφ : ‖φ‖ = 1) (hζ : ‖ζ‖ = 1)
    (h : inner ℂ φ ζ = 0) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖twoState t φ ζ‖ = 1 := by
  have hi := twoState_inner φ ζ hφ hζ h t t
  have hs : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
    Real.mul_self_sqrt (by nlinarith)
  rw [hs] at hi
  have h2 : ‖twoState t φ ζ‖ ^ 2 = 1 := by
    rw [← re_inner_self', hi, Complex.ofReal_re]; ring
  nlinarith [norm_nonneg (twoState t φ ζ)]

theorem fvec_basis_inner {n : ℕ} (x y : Qubits n) :
    inner ℂ (fvec (basisVec n x)) (fvec (basisVec n y)) = if x = y then 1 else 0 := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  change ∑ z, inner ℂ (basisVec n x z) (basisVec n y z) = _
  simp only [basisVec, Pi.single_apply, RCLike.inner_apply']
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : z = x
    · subst h1; simp [h]
    · simp [h1]

theorem fvec_basis_norm {n : ℕ} (x : Qubits n) : ‖fvec (basisVec n x)‖ = 1 := by
  have h := fvec_basis_inner x x
  rw [if_pos rfl] at h
  have h2 : ‖fvec (basisVec n x)‖ ^ 2 = 1 := by rw [← re_inner_self', h]; simp
  nlinarith [norm_nonneg (fvec (basisVec n x))]

theorem bket_inner {n : ℕ} (x y : Fin n → ℕ) :
    inner ℂ (bket x) (bket y) = if x = y then 1 else 0 := by
  unfold bket
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply, RCLike.inner_apply']
  by_cases h : y = x
  · subst h; simp
  · simp [h, Ne.symm h]

theorem bket_norm {n : ℕ} (x : Fin n → ℕ) : ‖bket x‖ = 1 := by
  have h := bket_inner x x
  rw [if_pos rfl] at h
  have h2 : ‖bket x‖ ^ 2 = 1 := by rw [← re_inner_self', h]; simp
  nlinarith [norm_nonneg (bket x)]

/-! occupation numbers -/

theorem occNum_occRange (n lo hi : ℕ) (hlh : lo ≤ hi) (hn : hi ≤ n) :
    occNum (occRange n lo hi) = hi - lo := by
  unfold occNum
  rw [← Nat.card_Ico lo hi]
  apply Finset.card_bij (fun (j : Fin n) _ => j.val)
  · intro j hj
    rw [Finset.mem_filter_univ] at hj
    unfold occRange at hj
    split_ifs at hj with h
    · exact Finset.mem_Ico.2 h
    · exact absurd hj (by decide)
  · intro j _ k _ h
    exact Fin.ext h
  · intro m hm
    rw [Finset.mem_Ico] at hm
    refine ⟨⟨m, by omega⟩, ?_, rfl⟩
    rw [Finset.mem_filter_univ]
    unfold occRange
    rw [if_pos hm]

theorem twoState_support {n : ℕ} (t : ℝ) (x y z : Qubits n) (hz : z ≠ x) (hz' : z ≠ y) :
    twoState t (fvec (basisVec n x)) (fvec (basisVec n y)) z = 0 := by
  change ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * basisVec n x z + ((t : ℝ) : ℂ) * basisVec n y z = 0
  simp [basisVec, Pi.single_apply, hz, hz']

/-! columns of Pauli strings -/

theorem pauliString_col {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (y z : Qubits n)
    (c : Fin n → ℂ) (h : ∀ k a, σ k a (y k) = if a = z k then c k else 0) :
    (pauliString σ).mulVec (basisVec n y) = (∏ k, c k) • basisVec n z := by
  funext x
  simp only [basisVec]
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, pauliString, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.prod_congr _ _ (fun k => h k (x k)), Fintype.prod_ite_zero]
  by_cases hx : x = z
  · subst hx; simp
  · have : ¬ ∀ k, x k = z k := fun hk => hx (funext hk)
    rw [if_neg this, Pi.single_apply, if_neg hx, mul_zero]

theorem occR (n lo hi : ℕ) (k : Fin n) : occRange n lo hi k = if lo ≤ k.val ∧ k.val < hi then 1 else 0 := rfl

theorem maj0_vac (n : ℕ) (hn : 4 ≤ n) :
    (majorana n ⟨0, by omega⟩).mulVec (basisVec n (occRange n 0 0)) = basisVec n (occRange n 0 1) := by
  have := pauliString_col (fun k : Fin n => if k.val < (0 : ℕ) / 2 then pauliZ
      else if k.val = (0 : ℕ) / 2 then (if (0 : ℕ) % 2 = 0 then pauliX else pauliY) else 1)
    (occRange n 0 0) (occRange n 0 1) (fun _ => 1) (by
      intro k a
      simp only [occR]
      fin_cases a <;> by_cases hk : k.val = 0 <;> simp [hk, pauliX, Matrix.one_apply] <;> omega)
  simpa [majorana] using this

theorem maj0_four (n : ℕ) (hn : 4 ≤ n) :
    (majorana n ⟨0, by omega⟩).mulVec (basisVec n (occRange n 0 4)) = basisVec n (occRange n 1 4) := by
  have := pauliString_col (fun k : Fin n => if k.val < (0 : ℕ) / 2 then pauliZ
      else if k.val = (0 : ℕ) / 2 then (if (0 : ℕ) % 2 = 0 then pauliX else pauliY) else 1)
    (occRange n 0 4) (occRange n 1 4) (fun _ => 1) (by
      intro k a
      simp only [occR]
      fin_cases a <;> by_cases hk : k.val = 0 <;> by_cases hk4 : k.val < 4 <;>
        simp [hk, hk4, pauliX, Matrix.one_apply] <;> omega)
  simpa [majorana] using this

theorem maj_col_gen {n : ℕ} (p : Fin (2 * n)) (y z : Qubits n) (c : Fin n → ℂ)
    (h : ∀ k a, (if k.val < p.val / 2 then pauliZ else if k.val = p.val / 2 then
      (if p.val % 2 = 0 then pauliX else pauliY) else 1) a (y k) = if a = z k then c k else 0) :
    (majorana n p).mulVec (basisVec n y) = (∏ k, c k) • basisVec n z :=
  pauliString_col _ y z c h

theorem gam2_vac (n : ℕ) (hn : 4 ≤ n) (p : Fin (2 * n)) (hp : p.val = 2) :
    (majorana n p).mulVec (basisVec n (occRange n 0 0)) = basisVec n (occRange n 1 2) := by
  have := maj_col_gen p (occRange n 0 0) (occRange n 1 2) (fun _ => 1) (by
    intro k a
    rw [hp]
    simp only [occR]
    fin_cases a <;> by_cases hk : k.val = 0 <;> by_cases hk1 : k.val = 1 <;>
      simp [hk, hk1, pauliX, pauliZ, Matrix.one_apply] <;> omega)
  simpa using this

theorem gam3_vac (n : ℕ) (hn : 4 ≤ n) (p : Fin (2 * n)) (hp : p.val = 3) :
    (majorana n p).mulVec (basisVec n (occRange n 0 0)) = Complex.I • basisVec n (occRange n 1 2) := by
  have := maj_col_gen p (occRange n 0 0) (occRange n 1 2)
    (fun k => if k.val = 1 then Complex.I else 1) (by
    intro k a
    rw [hp]
    simp only [occR]
    fin_cases a <;> by_cases hk : k.val = 0 <;> by_cases hk1 : k.val = 1 <;>
      simp [hk, hk1, pauliY, pauliZ, Matrix.one_apply] <;> omega)
  rw [this]
  congr 1
  rw [Finset.prod_ite]
  have h1 : (Finset.univ.filter (fun k : Fin n => k.val = 1)) = {⟨1, by omega⟩} := by
    ext k; simp [Fin.ext_iff]
  rw [h1]
  simp

theorem gam0_e1 (n : ℕ) (hn : 4 ≤ n) (p : Fin (2 * n)) (hp : p.val = 0) :
    (majorana n p).mulVec (basisVec n (occRange n 1 2)) = basisVec n (occRange n 0 2) := by
  have := maj_col_gen p (occRange n 1 2) (occRange n 0 2) (fun _ => 1) (by
    intro k a
    rw [hp]
    simp only [occR]
    fin_cases a <;> by_cases hk : k.val = 0 <;> by_cases hk1 : k.val = 1 <;>
      by_cases hk2 : k.val < 2 <;>
      simp [hk, hk1, hk2, pauliX, Matrix.one_apply] <;> omega)
  simpa using this

theorem gam1_e1 (n : ℕ) (hn : 4 ≤ n) (p : Fin (2 * n)) (hp : p.val = 1) :
    (majorana n p).mulVec (basisVec n (occRange n 1 2)) = Complex.I • basisVec n (occRange n 0 2) := by
  have := maj_col_gen p (occRange n 1 2) (occRange n 0 2)
    (fun k => if k.val = 0 then Complex.I else 1) (by
    intro k a
    rw [hp]
    simp only [occR]
    fin_cases a <;> by_cases hk : k.val = 0 <;> by_cases hk1 : k.val = 1 <;>
      by_cases hk2 : k.val < 2 <;>
      simp [hk, hk1, hk2, pauliY, Matrix.one_apply] <;> omega)
  rw [this]
  congr 1
  rw [Finset.prod_ite]
  have h1 : (Finset.univ.filter (fun k : Fin n => k.val = 0)) = {⟨0, by omega⟩} := by
    ext k; simp [Fin.ext_iff]
  rw [h1]
  simp

open scoped Matrix

theorem pauliString_herm {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ k, (σ k).IsHermitian) : (pauliString σ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliString, star_prod]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  have := congrFun (congrFun (h k) (x k)) (y k)
  rw [Matrix.conjTranspose_apply] at this
  exact this

theorem pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem pauliY_herm : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

theorem pauliZ_herm : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

theorem majorana_herm (n : ℕ) (p : Fin (2 * n)) : (majorana n p).IsHermitian := by
  apply pauliString_herm
  intro k
  split_ifs
  · exact pauliZ_herm
  · exact pauliX_herm
  · exact pauliY_herm
  · exact Matrix.isHermitian_one


theorem adj_annihilator (n : ℕ) (j : Fin n) :
    (annihilator n j)ᴴ = (1 / 2 : ℂ) • (majorana n ⟨2 * j.val, by omega⟩ -
      Complex.I • majorana n ⟨2 * j.val + 1, by omega⟩) := by
  unfold annihilator
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (majorana_herm _ _).eq, (majorana_herm _ _).eq]
  have h1 : star (1 / 2 : ℂ) = 1 / 2 := by rw [star_div₀, star_one]; norm_num
  have h2 : star Complex.I = -Complex.I := Complex.conj_I
  rw [h1, h2, neg_smul, ← sub_eq_add_neg]

theorem createOp_single (n : ℕ) (j : Fin n) :
    createOp n (Pi.single j 1) = (annihilator n j)ᴴ := by
  unfold createOp
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem wedge_e01 (n : ℕ) (hn : 4 ≤ n) :
    wedgeCoeff n 2 ![Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1] =
      basisVec n (occRange n 0 2) := by
  unfold wedgeCoeff
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.cons_val_succ, Matrix.cons_val_zero, createOp_single]
  have hvac : (fun _ : Fin n => (0 : Fin 2)) = occRange n 0 0 := by
    funext k; simp [occR]
  rw [hvac]
  simp only [adj_annihilator]
  have e1 : ((1 / 2 : ℂ) • (majorana n ⟨2 * 1, by omega⟩ -
      Complex.I • majorana n ⟨2 * 1 + 1, by omega⟩)) *ᵥ
        (basisVec n (occRange n 0 0)) = basisVec n (occRange n 1 2) := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      gam2_vac n hn _ rfl, gam3_vac n hn _ rfl, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  have e2 : ((1 / 2 : ℂ) • (majorana n ⟨2 * 0, by omega⟩ -
      Complex.I • majorana n ⟨2 * 0 + 1, by omega⟩)) *ᵥ
        (basisVec n (occRange n 1 2)) = basisVec n (occRange n 0 2) := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      gam0_e1 n hn _ rfl, gam1_e1 n hn _ rfl, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  rw [e1, e2]

theorem slater_e01 (n : ℕ) (hn : 4 ≤ n) : fvec (basisVec n (occRange n 0 2)) ∈ slaterK n 2 := by
  refine ⟨0, ![Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1], ?_, fun x => ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Pi.single_apply]
  · rw [wedge_e01 n hn]
    simp
    rfl

theorem maj_twoState (n : ℕ) (hn : 4 ≤ n) (t : ℝ) :
    fvec ((majorana n ⟨0, by omega⟩).mulVec (fun x =>
      twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4))) x)) =
      twoState t (fvec (basisVec n (occRange n 0 1))) (fvec (basisVec n (occRange n 1 4))) := by
  have hv : (fun x => twoState t (fvec (basisVec n (occRange n 0 0)))
      (fvec (basisVec n (occRange n 0 4))) x) = ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) •
        basisVec n (occRange n 0 0) + ((t : ℝ) : ℂ) • basisVec n (occRange n 0 4) := by
    funext x; rfl
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, maj0_vac n hn, maj0_four n hn]
  ext x
  rfl

theorem twoState_mem_parity {n : ℕ} (t : ℝ) (y z : Qubits n) (σ : Fin 2)
    (hy : occNum y % 2 = (σ : ℕ)) (hz : occNum z % 2 = (σ : ℕ)) :
    twoState t (fvec (basisVec n y)) (fvec (basisVec n z)) ∈ paritySector n σ := by
  apply Submodule.subset_span
  intro x hx
  exact twoState_support t y z x (fun h => hx (h ▸ hy)) (fun h => hx (h ▸ hz))

theorem twoState_mem_number {n : ℕ} (t : ℝ) (y z : Qubits n) (k : ℕ)
    (hy : occNum y = k) (hz : occNum z = k) :
    twoState t (fvec (basisVec n y)) (fvec (basisVec n z)) ∈ numberSector n k := by
  apply Submodule.subset_span
  intro x hx
  exact twoState_support t y z x (fun h => hx (h ▸ hy)) (fun h => hx (h ▸ hz))

theorem distTo_le_pdist {α : Type*} (ψ : Ell2 α) (C : Set (Ell2 α)) (g : Ell2 α) (hg : g ∈ C) :
    distTo ψ C ≤ pdist ψ g := by
  unfold distTo
  have hbdd : BddBelow (pdist ψ '' C) := ⟨0, by
    rintro _ ⟨g', _, rfl⟩
    exact Real.sqrt_nonneg _⟩
  exact csInf_le hbdd ⟨g, hg, rfl⟩

theorem distTo_anti {α : Type*} (ψ : Ell2 α) (C D : Set (Ell2 α)) (hCD : C ⊆ D) (hC : C.Nonempty) :
    distTo ψ D ≤ distTo ψ C := by
  unfold distTo
  have hbdd : BddBelow (pdist ψ '' D) := ⟨0, by
    rintro _ ⟨g', _, rfl⟩
    exact Real.sqrt_nonneg _⟩
  exact csInf_le_csInf hbdd (hC.image _) (Set.image_mono hCD)

theorem occ_ne (n : ℕ) (hn : 4 ≤ n) (l1 h1 l2 h2 : ℕ) (k : ℕ) (hk : k < n)
    (h : (l1 ≤ k ∧ k < h1) ≠ (l2 ≤ k ∧ k < h2)) : occRange n l1 h1 ≠ occRange n l2 h2 := by
  intro he
  have := congrFun he ⟨k, hk⟩
  simp only [occR] at this
  apply h
  apply propext
  constructor
  · intro hh; by_contra hh2; rw [if_pos hh, if_neg hh2] at this; exact absurd this (by decide)
  · intro hh; by_contra hh2; rw [if_neg hh2, if_pos hh] at this; exact absurd this (by decide)

end W3D15

open GaussFlowTest
open GaussTesting FermiCap.Gaussian Asymptotics

theorem solution :
    ∃ c : ℝ, 0 < c ∧
    (∀ (n : ℕ), 4 ≤ n → ∀ (T S : Set (Ell2 (Qubits n))),
      ((T = Gf n ∧ S = Set.univ) ∨ (∃ σ : Fin 2, T = GFsig n σ ∧ S = paritySector n σ) ∨
        (T = slaterSet n ∧ S = Set.univ) ∨ (T = slaterK n 2 ∧ S = numberSector n 2)) →
      ∀ a b δ : ℝ, 0 ≤ a → a < b → b ≤ 1 / 5 → 0 < δ → δ < 1 / 2 →
      ∀ (N : ℕ) (E : Ell2 (Fin N → Qubits n) →L[ℂ] Ell2 (Fin N → Qubits n)),
        IsCopyTesterOn S T N E a b δ →
        Real.log (1 / (4 * δ * (1 - δ))) ≤
            N * (-Real.log (Real.cos (Real.arcsin b - Real.arcsin a) ^ 2)) ∧
          (δ ≤ 1 / 4 → c * ((b - a) ^ 2)⁻¹ * Real.log (1 / δ) ≤ N)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ T : Set (Ell2 (Fin n → ℕ)), (T = Gb0 n ∨ T = Coh n ∨ T = Gb n ∨
        T = phaseOrbit (bvac n)) →
      ∀ a b δ : ℝ, 0 ≤ a → a < b → b ≤ 1 / 5 → 0 < δ → δ < 1 / 2 →
      ∀ (N : ℕ) (E : Ell2 (Fin N → Fin n → ℕ) →L[ℂ] Ell2 (Fin N → Fin n → ℕ)),
        IsCopyTesterOn Set.univ T N E a b δ →
        Real.log (1 / (4 * δ * (1 - δ))) ≤
            N * (-Real.log (Real.cos (Real.arcsin b - Real.arcsin a) ^ 2)) ∧
          (δ ≤ 1 / 4 → c * ((b - a) ^ 2)⁻¹ * Real.log (1 / δ) ≤ N)) := by
  refine ⟨1 / 36, by norm_num, ?_, ?_⟩
  · intro n hn T S hTS a b δ ha hab hb hδ0 hδ1 N E hE
    have ha5 : a ≤ 1 / 5 := by linarith
    have hb0 : 0 ≤ b := by linarith
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    obtain ⟨hDa, -⟩ := lemma_D_14 a ha ha5
    obtain ⟨hDb, -⟩ := lemma_D_14 b hb0 hb
    obtain ⟨da1, da2, da3, -, da5⟩ := hDa n hn
    obtain ⟨db1, db2, db3, -, db5⟩ := hDb n hn
    rw [W3D15.maj_twoState n hn] at da3 db3
    have hne04 : occRange n 0 0 ≠ occRange n 0 4 :=
      W3D15.occ_ne n hn 0 0 0 4 0 (by omega) (by simp)
    have hne14 : occRange n 0 1 ≠ occRange n 1 4 :=
      W3D15.occ_ne n hn 0 1 1 4 0 (by omega) (by simp)
    have hne24 : occRange n 0 2 ≠ occRange n 2 4 :=
      W3D15.occ_ne n hn 0 2 2 4 0 (by omega) (by simp)
    have orth : ∀ y z : Qubits n, y ≠ z → inner ℂ (fvec (basisVec n y)) (fvec (basisVec n z)) = 0 :=
      fun y z h => by rw [W3D15.fvec_basis_inner, if_neg h]
    have nrm : ∀ (y z : Qubits n), y ≠ z → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ‖twoState t (fvec (basisVec n y)) (fvec (basisVec n z))‖ = 1 :=
      fun y z h t ht0 ht1 => W3D15.twoState_norm _ _ (W3D15.fvec_basis_norm y)
        (W3D15.fvec_basis_norm z) (orth y z h) t ht0 ht1
    have ov : ∀ (y z : Qubits n), y ≠ z →
        inner ℂ (twoState a (fvec (basisVec n y)) (fvec (basisVec n z)))
          (twoState b (fvec (basisVec n y)) (fvec (basisVec n z))) =
          ((Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b : ℝ) : ℂ) :=
      fun y z h => W3D15.twoState_inner _ _ (W3D15.fvec_basis_norm y) (W3D15.fvec_basis_norm z)
        (orth y z h) a b
    have o00 : occNum (occRange n 0 0) = 0 := W3D15.occNum_occRange n 0 0 le_rfl (by omega)
    have o04 : occNum (occRange n 0 4) = 4 := W3D15.occNum_occRange n 0 4 (by omega) hn
    have o01 : occNum (occRange n 0 1) = 1 := W3D15.occNum_occRange n 0 1 (by omega) (by omega)
    have o14 : occNum (occRange n 1 4) = 3 := W3D15.occNum_occRange n 1 4 (by omega) hn
    have o02 : occNum (occRange n 0 2) = 2 := W3D15.occNum_occRange n 0 2 (by omega) (by omega)
    have o24 : occNum (occRange n 2 4) = 2 := W3D15.occNum_occRange n 2 4 (by omega) hn
    rcases hTS with ⟨rfl, rfl⟩ | ⟨σ, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact W3D15.core_bound Set.univ (Gf n) a b δ ha hab hb hδ0 hδ1 N E hE _ _
        (nrm _ _ hne04 a ha ha1) (nrm _ _ hne04 b hb0 hb1) trivial trivial (le_of_eq da1)
        (ge_of_eq db1) (ov _ _ hne04)
    · fin_cases σ
      · exact W3D15.core_bound _ (GFsig n 0) a b δ ha hab hb hδ0 hδ1 N E hE _ _
          (nrm _ _ hne04 a ha ha1) (nrm _ _ hne04 b hb0 hb1)
          (W3D15.twoState_mem_parity a _ _ 0 (by rw [o00]; rfl) (by rw [o04]; rfl))
          (W3D15.twoState_mem_parity b _ _ 0 (by rw [o00]; rfl) (by rw [o04]; rfl))
          (le_of_eq da2) (ge_of_eq db2) (ov _ _ hne04)
      · exact W3D15.core_bound _ (GFsig n 1) a b δ ha hab hb hδ0 hδ1 N E hE _ _
          (nrm _ _ hne14 a ha ha1) (nrm _ _ hne14 b hb0 hb1)
          (W3D15.twoState_mem_parity a _ _ 1 (by rw [o01]; rfl) (by rw [o14]; rfl))
          (W3D15.twoState_mem_parity b _ _ 1 (by rw [o01]; rfl) (by rw [o14]; rfl))
          (le_of_eq da3) (ge_of_eq db3) (ov _ _ hne14)
    · exact W3D15.core_bound Set.univ (slaterSet n) a b δ ha hab hb hδ0 hδ1 N E hE _ _
        (nrm _ _ hne24 a ha ha1) (nrm _ _ hne24 b hb0 hb1) trivial trivial (le_of_eq da5)
        (ge_of_eq db5) (ov _ _ hne24)
    · have hg := W3D15.slater_e01 n hn
      have hsub : slaterK n 2 ⊆ slaterSet n := by
        intro g hg'
        exact Set.mem_iUnion₂.2 ⟨2, by simp; omega, hg'⟩
      have hda : distTo (twoState a (fvec (basisVec n (occRange n 0 2)))
          (fvec (basisVec n (occRange n 2 4)))) (slaterK n 2) ≤ a := by
        refine (W3D15.distTo_le_pdist _ _ _ hg).trans (le_of_eq ?_)
        unfold pdist
        have hin : inner ℂ (fvec (basisVec n (occRange n 0 2))) (twoState a
            (fvec (basisVec n (occRange n 0 2))) (fvec (basisVec n (occRange n 2 4)))) =
            ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) := by
          simp only [twoState, inner_add_right, inner_smul_right, W3D15.fvec_basis_inner,
            if_pos rfl, if_neg hne24]
          simp
        rw [hin, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by nlinarith)]
        rw [show (1 : ℝ) - (1 - a ^ 2) = a ^ 2 by ring, Real.sqrt_sq ha]
      have hdb : b ≤ distTo (twoState b (fvec (basisVec n (occRange n 0 2)))
          (fvec (basisVec n (occRange n 2 4)))) (slaterK n 2) := by
        have h := W3D15.distTo_anti (twoState b (fvec (basisVec n (occRange n 0 2)))
          (fvec (basisVec n (occRange n 2 4)))) _ _ hsub ⟨_, hg⟩
        linarith
      exact W3D15.core_bound _ (slaterK n 2) a b δ ha hab hb hδ0 hδ1 N E hE _ _
        (nrm _ _ hne24 a ha ha1) (nrm _ _ hne24 b hb0 hb1)
        (W3D15.twoState_mem_number a _ _ 2 o02 o24) (W3D15.twoState_mem_number b _ _ 2 o02 o24)
        hda hdb (ov _ _ hne24)
  · intro n hn T hT a b δ ha hab hb hδ0 hδ1 N E hE
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ha5 : a ≤ 1 / 5 := by linarith
    have hb0 : 0 ≤ b := by linarith
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    obtain ⟨-, hDa⟩ := lemma_D_14 a ha ha5
    obtain ⟨-, hDb⟩ := lemma_D_14 b hb0 hb
    obtain ⟨da1, da2, da3, da4⟩ := hDa m
    obtain ⟨db1, db2, db3, db4⟩ := hDb m
    have hsne : ∀ k : ℕ, k ≠ 0 → (Pi.single (0 : Fin (m + 1)) 0 : Fin (m + 1) → ℕ) ≠
        Pi.single (0 : Fin (m + 1)) k := by
      intro k hk h
      have := congrFun h 0
      simp at this
      exact hk this.symm
    have orth : ∀ y z : Fin (m + 1) → ℕ, y ≠ z → inner ℂ (bket y) (bket z) = 0 :=
      fun y z h => by rw [W3D15.bket_inner, if_neg h]
    have nrm : ∀ (y z : Fin (m + 1) → ℕ), y ≠ z → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ‖twoState t (bket y) (bket z)‖ = 1 :=
      fun y z h t ht0 ht1 => W3D15.twoState_norm _ _ (W3D15.bket_norm y) (W3D15.bket_norm z)
        (orth y z h) t ht0 ht1
    have ov : ∀ (y z : Fin (m + 1) → ℕ), y ≠ z →
        inner ℂ (twoState a (bket y) (bket z)) (twoState b (bket y) (bket z)) =
          ((Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b : ℝ) : ℂ) :=
      fun y z h => W3D15.twoState_inner _ _ (W3D15.bket_norm y) (W3D15.bket_norm z)
        (orth y z h) a b
    rcases hT with rfl | rfl | rfl | rfl
    · exact W3D15.core_bound Set.univ _ a b δ ha hab hb hδ0 hδ1 N E hE _ _
        (nrm _ _ (hsne 1 one_ne_zero) a ha ha1) (nrm _ _ (hsne 1 one_ne_zero) b hb0 hb1)
        trivial trivial (le_of_eq da1) (ge_of_eq db1) (ov _ _ (hsne 1 one_ne_zero))
    · exact W3D15.core_bound Set.univ _ a b δ ha hab hb hδ0 hδ1 N E hE _ _
        (nrm _ _ (hsne 2 two_ne_zero) a ha ha1) (nrm _ _ (hsne 2 two_ne_zero) b hb0 hb1)
        trivial trivial (le_of_eq da3) (ge_of_eq db3) (ov _ _ (hsne 2 two_ne_zero))
    · exact W3D15.core_bound Set.univ _ a b δ ha hab hb hδ0 hδ1 N E hE _ _
        (nrm _ _ (hsne 3 (by norm_num)) a ha ha1) (nrm _ _ (hsne 3 (by norm_num)) b hb0 hb1)
        trivial trivial (le_of_eq da4) (ge_of_eq db4) (ov _ _ (hsne 3 (by norm_num)))
    · exact W3D15.core_bound Set.univ _ a b δ ha hab hb hδ0 hδ1 N E hE _ _
        (nrm _ _ (hsne 1 one_ne_zero) a ha ha1) (nrm _ _ (hsne 1 one_ne_zero) b hb0 hb1)
        trivial trivial (le_of_eq da2) (ge_of_eq db2) (ov _ _ (hsne 1 one_ne_zero))
