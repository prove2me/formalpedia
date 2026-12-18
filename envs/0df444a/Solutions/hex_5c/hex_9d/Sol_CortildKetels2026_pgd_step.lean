-- Prove2me | solution 1 for CortildKetels2026.pgd_step
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:21:31.339722+00:00
-- url     : https://prove2.me/submissions/0dc2c5e2-0560-45a9-a1cf-cd0955307502

import Theorems.hex_1a.hex_12.Thm_CortildKetels2026_descent_lemma
open CortildKetels2026 Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace Gradient
noncomputable section
open Classical
namespace ProximalBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def err (f : E → ℝ) (γ : ℝ) (x z : E) : ℝ :=
  f x - f z + ⟪∇ f x, z - x⟫ + ‖z-x‖^2 / (2*γ)
def gradErr (f : E → ℝ) (γ : ℝ) (x z : E) : E :=
  ∇ f x - ∇ f z + (1/γ) • (z-x)
def gap (f : E → ℝ) (h : E → EReal) (F : ℝ) (z : E) : ℝ := f z + (h z).toReal - F
def Opt (f : E → ℝ) (h : E → EReal) (F γ : ℝ) (x : E) (t : ℝ) (p : E) : Prop :=
  h p ≠ ⊤ ∧ ∀ z, h z ≠ ⊤ → gap f h F p + err f γ x p / t ≤ gap f h F z + err f γ x z / t

private lemma weak_tangent (f : E → ℝ) (m : ℝ) (hf : Differentiable ℝ f)
    (hwc : WeaklyConvex m f) (z d : E) :
    f z + ⟪∇ f z, d⟫ - m / 2 * ‖d‖^2 ≤ f (z + d) := by
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap z (z + d)
  have h0 : l 0 = z := by simp [l]
  have h1 : l 1 = z + d := by simp [l]
  have hl : HasDerivAt l d 0 := by
    simpa using (AffineMap.hasDerivAt_lineMap : HasDerivAt l (z + d - z) 0)
  have hdf : HasDerivAt (f ∘ l) ⟪∇ f z, d⟫ 0 :=
    (hf z).hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have hc := ConvexOn.comp_affineMap l hwc
  have hs := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) zero_lt_one
    (hdf.add (hl.norm_sq.const_mul (m / 2)))
  simp only [slope_def_field, Function.comp_apply, h0, h1, sub_zero, div_one,
    norm_add_sq_real] at hs
  linarith only [hs]

private lemma err_upper (f : E → ℝ) (m γ : ℝ) (hf : Differentiable ℝ f)
    (hwc : WeaklyConvex m f) (x z d : E) :
    err f γ x (z+d) ≤ err f γ x z + ⟪gradErr f γ x z, d⟫ + (1/γ+m)/2 * ‖d‖^2 := by
  unfold err gradErr
  rw [show z + d - x = z - x + d by abel, norm_add_sq_real, inner_add_right,
    inner_add_left, real_inner_smul_left]
  simp only [inner_sub_left, div_eq_mul_inv, mul_inv_rev]
  linarith only [weak_tangent f m hf hwc z d]

private lemma model (f : E → ℝ) (L m γ : ℝ) (hL : 0 < L) (hf : LSmooth L f)
    (hwc : WeaklyConvex m f) (hγ : 0 < γ) (hγL : γ ≤ 1/L) (x z : E) :
    0 ≤ err f γ x z ∧ ‖gradErr f γ x z‖^2 ≤ 2*(1/γ+m)*err f γ x z := by
  have hn (y : E) : 0 ≤ err f γ x y := by
    have h : L ≤ 1/γ := (le_div_iff₀ hγ).2 (by
      rw [mul_comm]; exact (le_div_iff₀ hL).1 hγL)
    have hq := mul_le_mul_of_nonneg_right h (sq_nonneg ‖y - x‖)
    rw [one_div] at hq
    unfold err
    rw [div_eq_mul_inv, mul_inv_rev]
    linarith only [descent_lemma f L hf x y, hq]
  refine ⟨hn z, ?_⟩
  let g := gradErr f γ x z
  let M := 1/γ + m
  have step (t : ℝ) : 0 ≤ err f γ x z - t * ‖g‖^2 + M/2 * (t^2 * ‖g‖^2) := by
    have h := (hn _).trans (err_upper f m γ hf.1 hwc x z ((-t) • g))
    rw [real_inner_smul_right, show gradErr f γ x z = g from rfl, real_inner_self_eq_norm_sq,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq] at h
    simpa only [neg_mul, ← sub_eq_add_neg] using h
  change ‖g‖^2 ≤ 2*M*err f γ x z
  rcases lt_or_ge 0 M with hM | hM
  · have h := step M⁻¹
    field_simp at h
    linarith only [h]
  · have h := err_upper f m γ hf.1 hwc x x (z-x)
    have hx : err f γ x x = 0 := by simp [err]
    have hg : gradErr f γ x x = 0 := by simp [gradErr]
    rw [add_sub_cancel, hx, hg, inner_zero_left, zero_add, zero_add] at h
    have hm : M / 2 ≤ 0 := by linarith only [hM]
    have hz : err f γ x z = 0 := le_antisymm
      (h.trans (mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg _))) (hn z)
    have hs := step 1
    rw [hz, one_pow, one_mul] at hs
    rw [hz, mul_zero]
    linarith only [hs, mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg ‖g‖)]

private lemma optimality (f : E → ℝ) (h : E → EReal) (F γ : ℝ) (hf : Differentiable ℝ f)
    (hprop : ProperExt h) (hconv : ConvexExt h) (hγ : 0 < γ) (x : E) (t : ℝ) (ht : 0 < t)
    (p : E) (hp : Opt f h F γ x t p) :
    -∇ f p - (1/t) • gradErr f γ x p ∈ subdiff h p := by
  intro w
  by_cases hw : h w = ⊤
  · rw [hw]; exact le_top
  have ep := EReal.coe_toReal hp.1 (hprop.2 p)
  have ew := EReal.coe_toReal hw (hprop.2 w)
  let d := w - p
  have df : HasDerivAt (fun r : ℝ => f (p + r • d)) ⟪∇ f p, d⟫ 0 := by
    rw [← (hf p).hasGradientAt.fderiv_apply]
    exact (hf p).hasFDerivAt.hasLineDerivAt d
  have dz : HasDerivAt (fun r : ℝ => p + r • d - x) d 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add p).sub_const x
  have de : HasDerivAt (fun r : ℝ => err f γ x (p + r • d)) ⟪gradErr f γ x p, d⟫ 0 := by
    have di := (hasDerivAt_const (0 : ℝ) (∇ f x)).inner ℝ dz
    have he := ((df.const_sub (f x)).add di).add (dz.norm_sq.div_const (2 * γ))
    have heq : ⟪gradErr f γ x p, d⟫ =
        -⟪∇ f p, d⟫ + ⟪∇ f x, d⟫ + 2 * ⟪p - x, d⟫ / (2 * γ) := by
      rw [gradErr, inner_add_left, inner_sub_left, real_inner_smul_left]
      field_simp
      ring
    rw [heq]
    simp only [zero_smul, add_zero, inner_zero_left] at he
    exact he
  have bound : (h p).toReal - (h w).toReal ≤ ⟪∇ f p, d⟫ + ⟪gradErr f γ x p, d⟫ / t := by
    apply ge_of_tendsto ((df.add (de.div_const t)).tendsto_slope_zero.mono_left
      (nhdsGT_le_nhdsNE 0))
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hc := hconv w p r hr.1.le hr.2
    have hz : r • w + (1 - r) • p = p + r • d := by unfold d; module
    rw [hz, ← ew, ← ep, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hc
    have hzfin := (hc.trans_lt (EReal.coe_lt_top _)).ne
    have hc' := EReal.toReal_le_toReal hc (hprop.2 _) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hc'
    have hm := hp.2 _ hzfin
    unfold gap at hm
    simp only [Pi.add_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_eq_div, le_div_iff₀ hr.1]
    linarith only [hc', hm]
  rw [← ep, ← ew, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left, inner_neg_left,
    real_inner_smul_left]
  unfold d at bound
  field_simp at bound ⊢
  linarith only [bound]

private lemma proxMidpoint (f : E → ℝ) (h : E → EReal) (L F γ : ℝ) (hL : 0 < L)
    (hf : LSmooth L f) (hprop : ProperExt h) (hconv : ConvexExt h)
    (hγ : 0 < γ) (hγL : γ ≤ 1/L) (x : E) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (a b : E) (ha : h a ≠ ⊤) (hb : h b ≠ ⊤) :
    ∃ w, h w ≠ ⊤ ∧ 2 * (gap f h F w + err f γ x w / t) + (2*γ)⁻¹ / 2 * ‖a-b‖^2 ≤
      (gap f h F a + err f γ x a / t) + (gap f h F b + err f γ x b / t) := by
  let w := (1/2 : ℝ) • a + (1/2 : ℝ) • b
  have hh := hconv a b (1/2) (by norm_num) (by norm_num)
  rw [show 1 - (1/2 : ℝ) = 1/2 by norm_num, ← EReal.coe_toReal ha (hprop.2 a),
    ← EReal.coe_toReal hb (hprop.2 b), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hh
  have hw : h w ≠ ⊤ := (hh.trans_lt (EReal.coe_lt_top _)).ne
  refine ⟨w, hw, ?_⟩
  rw [← EReal.coe_toReal hw (hprop.2 w), EReal.coe_le_coe_iff] at hh
  have hsum (y : E) : (a-y) + (b-y) = (2 : ℝ) • (w-y) := by
    dsimp [w]
    module
  have hlin (v y : E) : ⟪v, a-y⟫ + ⟪v, b-y⟫ = 2 * ⟪v, w-y⟫ := by
    rw [← inner_add_right, hsum, real_inner_smul_right]
  have hsquare (y : E) : ‖a-y‖^2 + ‖b-y‖^2 = 2 * ‖w-y‖^2 + ‖a-b‖^2 / 2 := by
    have he := parallelogram_law_with_norm ℝ (a-y) (b-y)
    rw [hsum, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
    linarith only [he]
  have hquad : f a + err f γ x a + (f b + err f γ x b) =
      2 * (f w + err f γ x w) + (2*γ)⁻¹ / 2 * ‖a-b‖^2 := by
    unfold err
    simp only [div_eq_mul_inv]
    linarith only [hlin (∇ f x) x, congrArg (fun r : ℝ => r * (2*γ)⁻¹) (hsquare x)]
  have hmid : 2 * err f γ x w ≤ err f γ x a + err f γ x b := by
    have hcoef : L / 2 ≤ (2*γ)⁻¹ := by
      rw [mul_inv]
      have hl := (le_one_div hL hγ).mpr hγL
      rw [one_div] at hl
      linarith only [hl]
    have hlinw := hlin (∇ f w) w
    have hsqw := hsquare w
    simp only [sub_self, inner_zero_right, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add] at hlinw hsqw
    linarith only [hquad, descent_lemma f L hf w a, descent_lemma f L hf w b, hlinw,
      congrArg (fun r : ℝ => L * r) hsqw, mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖a-b‖)]
  have hextra := mul_le_mul_of_nonneg_left hmid (sub_nonneg.mpr ((one_le_inv₀ ht).mpr ht1))
  unfold gap
  simp only [div_eq_mul_inv] at hquad ⊢
  linarith only [hh, hquad, hextra]

private lemma minimizer (f : E → ℝ) (h : E → EReal) (L F γ : ℝ) (hL : 0 < L) (hf : LSmooth L f)
    (hprop : ProperExt h) (hlsc : LowerSemicontinuous h) (hconv : ConvexExt h)
    (hγ : 0 < γ) (hγL : γ ≤ 1/L) (x : E) (hx : h x ≠ ⊤)
    (hb : ∀ z, h z ≠ ⊤ → 0 ≤ gap f h F z) (hn : ∀ z, 0 ≤ err f γ x z)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : ∃ p, Opt f h F γ x t p := by
  let J := fun z => gap f h F z + err f γ x z / t
  let S := J '' {z | h z ≠ ⊤}
  have hS : S.Nonempty := ⟨J x, x, hx, rfl⟩
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact add_nonneg (hb z hz) (div_nonneg (hn z) ht.le)
  have hlower (z : E) (hz : h z ≠ ⊤) : sInf S ≤ J z := csInf_le hB ⟨z, hz, rfl⟩
  obtain ⟨v, _, hv, hmem⟩ := exists_seq_tendsto_sInf hS hB
  change ∀ n, ∃ z, h z ≠ ⊤ ∧ J z = v n at hmem
  choose u hu heq using hmem
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    have hk : 0 < (2*γ)⁻¹ / 2 := by positivity
    have hε' : sInf S < sInf S + (2*γ)⁻¹ / 2 * ε^2 / 2 := by
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually (gt_mem_nhds hε'))
    refine ⟨N, ?_⟩
    intro m hm n hn'
    obtain ⟨w, hw, hwle⟩ := proxMidpoint f h L F γ hL hf hprop hconv hγ hγL x t ht ht1
      (u m) (u n) (hu m) (hu n)
    change 2 * J w + (2*γ)⁻¹ / 2 * ‖u m-u n‖^2 ≤ J (u m) + J (u n) at hwle
    rw [heq, heq] at hwle
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [hlower w hw, hwle, hN m hm, hN n hn']
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  let q := fun z => f z - F + err f γ x z / t
  have hq : Continuous q := by
    have hcf := hf.1.continuous
    unfold q err
    fun_prop
  have hlim : h p ≤ ((sInf S - q p : ℝ) : EReal) := by
    by_contra! hlt
    obtain ⟨r, hr, hrp⟩ := EReal.exists_between_coe_real hlt
    have hr' := EReal.coe_lt_coe_iff.mp hr
    have hsmall := (hv.sub ((hq.tendsto p).comp hp)).eventually (gt_mem_nhds hr')
    have hlarge := hp.eventually ((lowerSemicontinuousAt_iff.mp (hlsc p)) _ hrp)
    obtain ⟨n, hsn, hln⟩ := (hsmall.and hlarge).exists
    change v n - q (u n) < r at hsn
    rw [← heq] at hsn
    change (r : EReal) < h (u n) at hln
    rw [← EReal.coe_toReal (hu n) (hprop.2 _), EReal.coe_lt_coe_iff] at hln
    unfold J gap q at hsn
    linarith only [hsn, hln]
  refine ⟨p, (hlim.trans_lt (EReal.coe_lt_top _)).ne, ?_⟩
  intro z hz
  apply le_trans _ (hlower z hz)
  have hreal := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le (hprop.2 p)).trans hlim)
  unfold q at hreal
  unfold gap
  linarith only [hreal]

private lemma envelope_bisect (G : ℝ → ℝ) (a K : ℝ) (ha : a ≤ 1)
    (step : ∀ s t, a ≤ s → s ≤ t → t ≤ 1 → G t - G s ≤ K * (t-s)^2) :
    G 1 ≤ G a := by
  have refineBound (n : ℕ) : ∀ s t, a ≤ s → s ≤ t → t ≤ 1 →
      2^n * (G t - G s) ≤ K * (t-s)^2 := by
    induction n with
    | zero => simpa using step
    | succ n ih =>
      intro s t hs hst ht
      have left := ih s ((s+t)/2) hs (by linarith) (by linarith)
      have right := ih ((s+t)/2) t (by linarith) (by linarith) ht
      rw [pow_succ]
      linarith only [left, right]
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K * (1-a)^2 / (G 1 - G a))
    (show (1:ℝ) < 2 by norm_num)
  exact (not_lt_of_ge (refineBound n a 1 le_rfl ha le_rfl))
    ((div_lt_iff₀ (sub_pos.mpr h)).mp hn)

private lemma envelope (M μ C : ℝ) (hM : 0 ≤ M) (hμ : 0 < μ) (hC : 0 ≤ C)
    (D R : ℝ → ℝ) (hb : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ D t ∧ 0 ≤ R t ∧ D t + R t / t ≤ C)
    (hp : ∀ t ∈ Ioc (0:ℝ) 1, μ * t^2 * D t ≤ M * R t)
    (hc : ∀ s ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1, D t + R t / t ≤ D s + R s / t) :
    D 1 ≤ (M / (M + μ))^2 * C := by
  let G := fun t => (M + μ*t) * (D t + R t / t)
  have bound (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) : G 1 ≤ (M + μ*a) * C := by
    have ha0 := ha.1
    refine le_trans (envelope_bisect G a (μ*C/a) ha.2 ?_)
      (mul_le_mul_of_nonneg_left (hb a ha).2.2 (by positivity))
    intro s t hs hst ht
    have hs0 := ha0.trans_le hs
    have ht0 := hs0.trans_le hst
    have hsi : s ∈ Ioc (0:ℝ) 1 := ⟨hs0, hst.trans ht⟩
    have hti : t ∈ Ioc (0:ℝ) 1 := ⟨ht0, ht⟩
    have hD : D s ≤ C := (le_add_of_nonneg_right
      (div_nonneg (hb s hsi).2.1 hs0.le)).trans (hb s hsi).2.2
    calc
      G t - G s ≤ (M + μ*t) * (D s + R s / t) - G s :=
        sub_le_sub (mul_le_mul_of_nonneg_left (hc s hsi t hti) (by positivity)) le_rfl
      _ = μ * D s / t * (t-s)^2 +
          (t-s) / (s*t) * (μ*s^2*D s - M*R s) := by
        dsimp only [G]
        field_simp
        ring
      _ ≤ μ * D s / t * (t-s)^2 := add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr hst) (by positivity))
          (sub_nonpos.mpr (hp s hsi)))
      _ ≤ μ*C/a * (t-s)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hμ.le) ht0.le).trans
          (div_le_div_of_nonneg_left (by positivity) ha0 (hs.trans hst))
  have hlim : Tendsto (fun a : ℝ => (M + μ*a) * C) (𝓝[>] 0) (𝓝 (M*C)) := by
    simpa using (show Continuous (fun a : ℝ => (M + μ*a) * C) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hG : G 1 ≤ M*C := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha using bound a ha
  have h1 := hp 1 ⟨zero_lt_one, le_rfl⟩
  have hD1 : (M + μ) * D 1 ≤ M * (D 1 + R 1) := by linarith only [h1]
  simp only [G, mul_one, div_one] at hG
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hD1 (show 0 ≤ M + μ by positivity),
    mul_le_mul_of_nonneg_left hG hM]

private lemma prox_end (f : E → ℝ) (h : E → EReal) (F γ : ℝ) (hprop : ProperExt h)
    (hγ : 0 < γ) (x xp : E) (hx : h x ≠ ⊤) (hxp : IsProx h γ (x - γ • ∇ f x) xp) :
    Opt f h F γ x 1 xp := by
  have hpf : h xp ≠ ⊤ := by
    intro e
    have hh := hxp x
    rw [e, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hh
    exact EReal.add_ne_top hx (EReal.coe_ne_top _) (top_le_iff.mp hh)
  refine ⟨hpf, fun z hz => ?_⟩
  have aux (p : E) :
      gap f h F p + err f γ x p / 1 = (h p).toReal + ‖p - (x - γ • ∇ f x)‖ ^ 2 / (2 * γ)
        + (f x - F - γ / 2 * ‖∇ f x‖^2) := by
    rw [show p - (x - γ • ∇ f x) = p - x + γ • ∇ f x by abel,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm (∇ f x), norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    unfold gap err
    field_simp
    ring
  rw [aux, aux]
  apply add_le_add_left
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_add, EReal.coe_add, EReal.coe_toReal hpf (hprop.2 _), EReal.coe_toReal hz (hprop.2 _)]
  exact hxp z

end ProximalBound
open ProximalBound

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (h : E → EReal) (L m μ γ : ℝ) (hL : 0 < L) (hf : LSmooth L f)
    (hm : -L ≤ m ∧ m ≤ L) (hwc : WeaklyConvex m f)
    (hprop : ProperExt h) (hlsc : LowerSemicontinuous h) (hconv : ConvexExt h) (hμ : 0 < μ)
    (Finf : ℝ) (hFinf : IsGLB (Set.range fun z => (f z : EReal) + h z) (Finf : EReal))
    (hPL : ∀ z, h z ≠ ⊤ → ∀ g ∈ subdiff h z,
      (f z : EReal) + h z - Finf ≤ ((‖∇ f z + g‖ ^ 2 / (2 * μ) : ℝ) : EReal))
    (hγ : 0 < γ) (hγL : γ ≤ 1 / L) (x xp : E) (hx : h x ≠ ⊤)
    (hxp : IsProx h γ (x - γ • ∇ f x) xp) :
    (f xp : EReal) + h xp - Finf
      ≤ ((((1 + γ * m) / (1 + γ * m + γ * μ)) ^ 2 : ℝ) : EReal) * ((f x : EReal) + h x - Finf) := by
  have hM : 0 ≤ 1/γ+m := by
    have h := (le_div_iff₀ hL).mp hγL
    have h' : L ≤ 1/γ := (le_div_iff₀ hγ).mpr (by linarith)
    linarith [hm.1]
  have hval (z : E) (hz : h z ≠ ⊤) : (gap f h Finf z : EReal) = (f z : EReal) + h z - Finf := by
    rw [gap, EReal.coe_sub, EReal.coe_add, EReal.coe_toReal hz (hprop.2 z)]
  have hb (z : E) (hz : h z ≠ ⊤) : 0 ≤ gap f h Finf z := by
    apply sub_nonneg.mpr
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add, EReal.coe_toReal hz (hprop.2 z)]
    exact hFinf.1 ⟨z, rfl⟩
  have q := model f L m γ hL hf hwc hγ hγL x
  have endp := prox_end f h Finf γ hprop hγ x xp hx hxp
  have ex : ∀ t : ℝ, ∃ p, (t ∈ Ioc (0 : ℝ) 1 → Opt f h Finf γ x t p) ∧ (t = 1 → p = xp) := by
    intro t
    by_cases ht : t = 1
    · subst t; exact ⟨xp, fun _ => endp, fun _ => rfl⟩
    by_cases hi : t ∈ Ioc (0 : ℝ) 1
    · obtain ⟨p,hp⟩ := minimizer f h L Finf γ hL hf hprop hlsc hconv hγ hγL x hx hb
        (fun z => (q z).1) t hi.1 hi.2
      exact ⟨p, fun _ => hp, fun h => (ht h).elim⟩
    exact ⟨x, fun h => (hi h).elim, fun h => (ht h).elim⟩
  choose p hp hp1 using ex
  let D := fun t => gap f h Finf (p t)
  let R := fun t => err f γ x (p t)
  have res : D 1 ≤ ((1/γ+m)/(1/γ+m+μ))^2 * gap f h Finf x := by
    refine envelope _ _ _ hM hμ (hb x hx) D R ?_ ?_ ?_
    · intro t ht
      refine ⟨hb _ (hp t ht).1,(q _).1,?_⟩
      simpa [err, D, R] using (hp t ht).2 x hx
    · intro t ht
      have ht0 := ht.1
      have bound := hPL _ (hp t ht).1 _ (optimality f h Finf γ hf.1 hprop hconv hγ x t ht0 _ (hp t ht))
      rw [← hval _ (hp t ht).1, EReal.coe_le_coe_iff, ← add_sub_assoc, add_neg_cancel, zero_sub, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/t)] at bound
      field_simp at bound
      unfold D R
      linarith only [bound, (q (p t)).2]
    · exact fun s hs t ht => (hp t ht).2 _ (hp s hs).1
  have e : (1/γ+m)/(1/γ+m+μ) = (1+γ*m)/(1+γ*m+γ*μ) := by field_simp
  unfold D at res
  rw [hp1 1 rfl, e] at res
  rw [← hval xp endp.1, ← hval x hx, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  exact res