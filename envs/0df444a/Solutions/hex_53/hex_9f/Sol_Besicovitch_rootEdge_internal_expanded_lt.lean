-- Prove2me | solution 1 for Besicovitch.rootEdge_internal_expanded_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:45.51352+00:00
-- url     : https://prove2.me/submissions/0f72b9f0-7809-4f66-be5c-9e04dfe4369a

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_92.hex_80.Thm_Besicovitch_midpoint_crossDistance_le
public import Theorems.hex_1c.hex_bf.Thm_Besicovitch_barC_mem_isolation_box
public import Theorems.hex_99.hex_9e.Thm_Besicovitch_barC_pos
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates


section
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
private theorem norm_tangent {E : Type*} [SeminormedAddCommGroup E] (x : E) {r : ℝ}
    (hr : 0 < r) : ‖x‖ ≤ (‖x‖ ^ 2 + r ^ 2) / (2 * r) := by
  rw [le_div_iff₀ (by positivity : 0 < 2 * r)]
  nlinarith [sq_nonneg (‖x‖ - r)]
private theorem weighted_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖a • x + b • y‖ ^ 2 =
      (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    real_inner_smul_left, real_inner_smul_right]
  ring
private theorem twoPointTangent_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e x₁ x₂ : E) {c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ : ℝ}
    (he : ‖e‖ = 1) (hseparation : c ≤ ‖x₁ - x₂‖) (hc : 0 ≤ c)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hrho₁ : 0 < rho₁) (hrho₂ : 0 < rho₂)
    (hsigma : 0 < sigma) :
    A₁ * ‖e - (2 : ℝ) • x₁‖ + A₂ * ‖e - (2 : ℝ) • x₂‖ -
        d₁ * ‖x₁‖ - d₂ * ‖x₂‖ ≤
      twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ ‖x₁‖ ‖x₂‖ := by
  let g₁ := twoPointGain A₁ rho₁
  let g₂ := twoPointGain A₂ rho₂
  have hg₁ : 0 ≤ g₁ := div_nonneg hA₁ hrho₁.le
  have hg₂ : 0 ≤ g₂ := div_nonneg hA₂ hrho₂.le
  have htangent₁ : A₁ * ‖e - (2 : ℝ) • x₁‖ ≤
      A₁ / (2 * rho₁) * (‖e - (2 : ℝ) • x₁‖ ^ 2 + rho₁ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (norm_tangent (e - (2 : ℝ) • x₁) hrho₁) hA₁
    calc
      _ ≤ _ := h
      _ = _ := by ring
  have htangent₂ : A₂ * ‖e - (2 : ℝ) • x₂‖ ≤
      A₂ / (2 * rho₂) * (‖e - (2 : ℝ) • x₂‖ ^ 2 + rho₂ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (norm_tangent (e - (2 : ℝ) • x₂) hrho₂) hA₂
    calc
      _ ≤ _ := h
      _ = _ := by ring
  have hsquare (x : E) : ‖e - (2 : ℝ) • x‖ ^ 2 =
      1 + 4 * ‖x‖ ^ 2 - 4 * ⟪e, x⟫_ℝ := by
    rw [norm_sub_sq_real]
    simp only [he, one_pow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 2), real_inner_smul_right]
    ring
  let u := g₁ • x₁ + g₂ • x₂
  have hsep_sq : c ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
    nlinarith [norm_nonneg (x₁ - x₂)]
  have hu_sq : ‖u‖ ^ 2 ≤
      (g₁ + g₂) * (g₁ * ‖x₁‖ ^ 2 + g₂ * ‖x₂‖ ^ 2) - g₁ * g₂ * c ^ 2 := by
    rw [show ‖u‖ ^ 2 =
      (g₁ + g₂) * (g₁ * ‖x₁‖ ^ 2 + g₂ * ‖x₂‖ ^ 2) -
        g₁ * g₂ * ‖x₁ - x₂‖ ^ 2 by
      exact weighted_norm_sq x₁ x₂ hg₁ hg₂]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsep_sq (mul_nonneg hg₁ hg₂)) _
  have horientation : -2 * ⟪e, u⟫_ℝ ≤ sigma + ‖u‖ ^ 2 / sigma := by
    have hinner := real_inner_le_norm (-e) u
    simp only [inner_neg_left, norm_neg, he, one_mul] at hinner
    have hnorm : 2 * ‖u‖ ≤ sigma + ‖u‖ ^ 2 / sigma := by
      have h := norm_tangent u hsigma
      rw [show (‖u‖ ^ 2 + sigma ^ 2) / (2 * sigma) =
        (sigma + ‖u‖ ^ 2 / sigma) / 2 by field_simp; ring] at h
      linarith
    nlinarith
  have hu_scaled := (div_le_div_iff_of_pos_right hsigma).2 hu_sq
  have htangentSum := add_le_add htangent₁ htangent₂
  rw [hsquare x₁, hsquare x₂] at htangentSum
  have htangentSum' :
      A₁ * ‖e - (2 : ℝ) • x₁‖ + A₂ * ‖e - (2 : ℝ) • x₂‖ ≤
        A₁ / (2 * rho₁) * (1 + rho₁ ^ 2 + 4 * ‖x₁‖ ^ 2) +
          A₂ / (2 * rho₂) * (1 + rho₂ ^ 2 + 4 * ‖x₂‖ ^ 2) -
          2 * (twoPointGain A₁ rho₁ * ⟪e, x₁⟫_ℝ +
            twoPointGain A₂ rho₂ * ⟪e, x₂⟫_ℝ) := by
    calc
      _ ≤ _ := htangentSum
      _ = _ := by
        simp only [twoPointGain]
        field_simp [ne_of_gt hrho₁, ne_of_gt hrho₂]
        ring
  dsimp only [u, g₁, g₂] at horientation hu_scaled ⊢
  simp only [inner_add_right, real_inner_smul_right] at horientation
  have horientationBound :
      -2 * (twoPointGain A₁ rho₁ * ⟪e, x₁⟫_ℝ +
          twoPointGain A₂ rho₂ * ⟪e, x₂⟫_ℝ) ≤
        sigma +
          ((twoPointGain A₁ rho₁ + twoPointGain A₂ rho₂) *
              (twoPointGain A₁ rho₁ * ‖x₁‖ ^ 2 +
                twoPointGain A₂ rho₂ * ‖x₂‖ ^ 2) -
            twoPointGain A₁ rho₁ * twoPointGain A₂ rho₂ * c ^ 2) / sigma := by
    exact horientation.trans (add_le_add_right hu_scaled sigma)
  simp only [twoPointGain] at htangentSum' horientationBound
  simp only [twoPointUpper, twoPointGain] at ⊢
  linarith
private theorem twoPointUpper_eq_quadratic
    (c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ t₂ : ℝ) :
    twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ t₂ =
      twoPointBase c A₁ A₂ rho₁ rho₂ sigma +
        twoPointQuadratic1 A₁ A₂ rho₁ rho₂ sigma * t₁ ^ 2 +
        twoPointQuadratic2 A₁ A₂ rho₁ rho₂ sigma * t₂ ^ 2 -
          d₁ * t₁ - d₂ * t₂ := by
  simp only [twoPointUpper, twoPointBase, twoPointQuadratic1, twoPointQuadratic2,
    twoPointGain]
  ring
private theorem quadratic_le_max_endpoints {a b d l x u : ℝ} (ha : 0 ≤ a)
    (hlx : l ≤ x) (hxu : x ≤ u) :
    a * x ^ 2 + b * x + d ≤
      max (a * l ^ 2 + b * l + d) (a * u ^ 2 + b * u + d) := by
  by_cases hlu : l = u
  · subst u
    have hx : x = l := le_antisymm hxu hlx
    subst x
    exact le_max_left _ _
  have hwidth : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (hlx.trans hxu) hlu)
  have hleft : a * l ^ 2 + b * l + d ≤
      max (a * l ^ 2 + b * l + d) (a * u ^ 2 + b * u + d) := le_max_left _ _
  have hright : a * u ^ 2 + b * u + d ≤
      max (a * l ^ 2 + b * l + d) (a * u ^ 2 + b * u + d) := le_max_right _ _
  have hcurve : a * (x - l) * (x - u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha (sub_nonneg.mpr hlx))
      (sub_nonpos.mpr hxu)
  have hleftWeight : 0 ≤ u - x := sub_nonneg.mpr hxu
  have hrightWeight : 0 ≤ x - l := sub_nonneg.mpr hlx
  have hsecant :
      (u - l) * (a * x ^ 2 + b * x + d) ≤
        (u - x) * (a * l ^ 2 + b * l + d) +
          (x - l) * (a * u ^ 2 + b * u + d) := by
    nlinarith
  have hbound :
      (u - x) * (a * l ^ 2 + b * l + d) +
          (x - l) * (a * u ^ 2 + b * u + d) ≤
        (u - l) * max (a * l ^ 2 + b * l + d) (a * u ^ 2 + b * u + d) := by
    nlinarith [mul_le_mul_of_nonneg_left hleft hleftWeight,
      mul_le_mul_of_nonneg_left hright hrightWeight]
  exact (mul_le_mul_iff_of_pos_left hwidth).mp (hsecant.trans hbound)
private theorem twoPointUpper_le_vertices
    {c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ t₂ : ℝ}
    (hquadratic1 : 0 ≤ twoPointQuadratic1 A₁ A₂ rho₁ rho₂ sigma)
    (hquadratic2 : 0 ≤ twoPointQuadratic2 A₁ A₂ rho₁ rho₂ sigma)
    (ht₁_one : t₁ ≤ 1) (ht₂_one : t₂ ≤ 1) (hsum : c ≤ t₁ + t₂) :
    twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ t₂ ≤
      max (twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ 1 1)
        (max (twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ 1 (c - 1))
          (twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ (c - 1) 1)) := by
  have ht₁_lower : c - 1 ≤ t₁ := by linarith
  have ht₂_lower : c - 1 ≤ t₂ := by linarith
  have hsecond :
      twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ t₂ ≤
        max (twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ (c - t₁))
          (twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ 1) := by
    have h := quadratic_le_max_endpoints hquadratic2
      (show c - t₁ ≤ t₂ by linarith) ht₂_one (b := -d₂)
      (d := twoPointBase c A₁ A₂ rho₁ rho₂ sigma +
        twoPointQuadratic1 A₁ A₂ rho₁ rho₂ sigma * t₁ ^ 2 - d₁ * t₁)
    rw [twoPointUpper_eq_quadratic, twoPointUpper_eq_quadratic,
      twoPointUpper_eq_quadratic]
    convert h using 1 <;> ring_nf
  have hdiagonal :
      twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ (c - t₁) ≤
        max (twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ (c - 1) 1)
          (twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ 1 (c - 1)) := by
    have h := quadratic_le_max_endpoints (add_nonneg hquadratic1 hquadratic2)
      ht₁_lower ht₁_one
      (b := -2 * twoPointQuadratic2 A₁ A₂ rho₁ rho₂ sigma * c - d₁ + d₂)
      (d := twoPointBase c A₁ A₂ rho₁ rho₂ sigma +
        twoPointQuadratic2 A₁ A₂ rho₁ rho₂ sigma * c ^ 2 - d₂ * c)
    rw [twoPointUpper_eq_quadratic, twoPointUpper_eq_quadratic,
      twoPointUpper_eq_quadratic]
    convert h using 1 <;> ring_nf
  have htop :
      twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ 1 ≤
        max (twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ (c - 1) 1)
          (twoPointUpper c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ 1 1) := by
    have h := quadratic_le_max_endpoints hquadratic1 ht₁_lower ht₁_one (b := -d₁)
      (d := twoPointBase c A₁ A₂ rho₁ rho₂ sigma +
        twoPointQuadratic2 A₁ A₂ rho₁ rho₂ sigma - d₂)
    rw [twoPointUpper_eq_quadratic, twoPointUpper_eq_quadratic,
      twoPointUpper_eq_quadratic]
    convert h using 1 <;> ring_nf
  refine hsecond.trans (max_le ?_ ?_)
  · exact hdiagonal.trans <| max_le
      (le_max_right _ _ |>.trans <| le_max_right _ _)
      (le_max_left _ _ |>.trans <| le_max_right _ _)
  · exact htop.trans <| max_le
      (le_max_right _ _ |>.trans <| le_max_right _ _)
      (le_max_left _ _)
private theorem redPointUpper_vertices (c : ℝ) :
    redPointUpper c 1 1 = redPointVertex0 c ∧
      redPointUpper c 1 (c - 1) = redPointVertex1 c ∧
      redPointUpper c (c - 1) 1 = redPointVertex2 c := by
  norm_num [redPointUpper, redPointVertex0, redPointVertex1, redPointVertex2,
    twoPointUpper, twoPointGain]
  constructor
  · ring
  constructor <;> ring
private theorem bluePointUpper_vertices (c : ℝ) :
    bluePointUpper c 1 1 = bluePointVertex0 c ∧
      bluePointUpper c 1 (c - 1) = bluePointVertex1 c ∧
      bluePointUpper c (c - 1) 1 = bluePointVertex2 c := by
  norm_num [bluePointUpper, bluePointVertex0, bluePointVertex1, bluePointVertex2,
    twoPointUpper, twoPointGain]
  constructor
  · ring
  constructor <;> ring
private theorem redPointVertex_dominates :
    redPointVertex1 barC < redPointVertex0 barC ∧
      redPointVertex2 barC < redPointVertex0 barC := by
  rcases barC_mem_isolation_box with ⟨hlower, hupper⟩
  norm_num [redPointVertex0, redPointVertex1, redPointVertex2] at hlower hupper ⊢
  constructor <;> nlinarith [sq_nonneg (barC - 13866128436518096 / 10 ^ 16)]
private theorem bluePointVertex_dominates :
    bluePointVertex1 barC < bluePointVertex0 barC ∧
      bluePointVertex2 barC < bluePointVertex0 barC := by
  rcases barC_mem_isolation_box with ⟨hlower, hupper⟩
  norm_num [bluePointVertex0, bluePointVertex1, bluePointVertex2] at hlower hupper ⊢
  constructor <;> nlinarith [sq_nonneg (barC - 13866128436518096 / 10 ^ 16)]
private theorem redPointUpper_le_vertex0 {t₁ t₂ : ℝ} (ht₁ : t₁ ≤ 1) (ht₂ : t₂ ≤ 1)
    (hsum : barC ≤ t₁ + t₂) : redPointUpper barC t₁ t₂ ≤ redPointVertex0 barC := by
  have hvertices := twoPointUpper_le_vertices
    (c := barC) (A₁ := 25 / 2) (A₂ := 19 / 2) (rho₁ := 14 / 5) (rho₂ := 7 / 4)
    (sigma := 407 / 100) (d₁ := 0) (d₂ := 24 * barC) (t₁ := t₁) (t₂ := t₂)
    (by norm_num [twoPointQuadratic1, twoPointGain])
    (by norm_num [twoPointQuadratic2, twoPointGain]) ht₁ ht₂ hsum
  rw [← redPointUpper, ← redPointUpper, ← redPointUpper, ← redPointUpper] at hvertices
  rw [redPointUpper_vertices barC |>.1, redPointUpper_vertices barC |>.2.1,
    redPointUpper_vertices barC |>.2.2] at hvertices
  exact hvertices.trans <| max_le (le_rfl) <| max_le
    redPointVertex_dominates.1.le redPointVertex_dominates.2.le
private theorem bluePointUpper_le_vertex0 {t₁ t₂ : ℝ} (ht₁ : t₁ ≤ 1)
    (ht₂ : t₂ ≤ 1) (hsum : barC ≤ t₁ + t₂) :
    bluePointUpper barC t₁ t₂ ≤ bluePointVertex0 barC := by
  have hvertices := twoPointUpper_le_vertices
    (c := barC) (A₁ := 25 / 2) (A₂ := 19 / 2) (rho₁ := 113 / 40)
    (rho₂ := 213 / 100) (sigma := 24 / 5) (d₁ := 15 * barC - 3)
    (d₂ := 15 * barC + 3) (t₁ := t₁) (t₂ := t₂)
    (by norm_num [twoPointQuadratic1, twoPointGain])
    (by norm_num [twoPointQuadratic2, twoPointGain]) ht₁ ht₂ hsum
  rw [← bluePointUpper, ← bluePointUpper, ← bluePointUpper, ← bluePointUpper] at hvertices
  rw [bluePointUpper_vertices barC |>.1, bluePointUpper_vertices barC |>.2.1,
    bluePointUpper_vertices barC |>.2.2] at hvertices
  exact hvertices.trans <| max_le (le_rfl) <| max_le
    bluePointVertex_dominates.1.le bluePointVertex_dominates.2.le
private theorem redPointTangent_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p₁ p₂ : E) (he : ‖e‖ = 1) (hp₁ : ‖p₁‖ ≤ 1)
    (hp₂ : ‖p₂‖ ≤ 1) (hseparation : barC ≤ ‖p₁ - p₂‖) :
    (25 / 2) * ‖e - (2 : ℝ) • p₁‖ + (19 / 2) * ‖e - (2 : ℝ) • p₂‖ -
        24 * barC * ‖p₂‖ ≤ redPointVertex0 barC := by
  have htangent := twoPointTangent_le e p₁ p₂ (c := barC) (A₁ := 25 / 2)
    (A₂ := 19 / 2) (rho₁ := 14 / 5) (rho₂ := 7 / 4) (sigma := 407 / 100)
    (d₁ := 0) (d₂ := 24 * barC) he hseparation barC_pos.le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsum : barC ≤ ‖p₁‖ + ‖p₂‖ :=
    hseparation.trans (norm_sub_le p₁ p₂)
  have hupper : redPointUpper barC ‖p₁‖ ‖p₂‖ ≤ redPointVertex0 barC :=
    redPointUpper_le_vertex0 hp₁ hp₂ hsum
  simpa only [redPointUpper, zero_mul, sub_zero] using htangent.trans hupper
private theorem bluePointTangent_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e w₁ w₂ : E) (he : ‖e‖ = 1) (hw₁ : ‖w₁‖ ≤ 1)
    (hw₂ : ‖w₂‖ ≤ 1) (hseparation : barC ≤ ‖w₁ - w₂‖) :
    (25 / 2) * ‖e - (2 : ℝ) • w₁‖ + (19 / 2) * ‖e - (2 : ℝ) • w₂‖ -
        (15 * barC - 3) * ‖w₁‖ - (15 * barC + 3) * ‖w₂‖ ≤
      bluePointVertex0 barC := by
  have htangent := twoPointTangent_le e w₁ w₂ (c := barC) (A₁ := 25 / 2)
    (A₂ := 19 / 2) (rho₁ := 113 / 40) (rho₂ := 213 / 100) (sigma := 24 / 5)
    (d₁ := 15 * barC - 3) (d₂ := 15 * barC + 3) he hseparation barC_pos.le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsum : barC ≤ ‖w₁‖ + ‖w₂‖ :=
    hseparation.trans (norm_sub_le w₁ w₂)
  refine htangent.trans ?_
  change bluePointUpper barC ‖w₁‖ ‖w₂‖ ≤ bluePointVertex0 barC
  exact bluePointUpper_le_vertex0 hw₁ hw₂ hsum
private theorem rootEdge_internal_polynomial_lt :
    redPointVertex0 barC + bluePointVertex0 barC +
        95 * barC - 97 * barC ^ 2 - 6 < -5 := by
  rcases barC_mem_isolation_box with ⟨hlower, hupper⟩
  norm_num [redPointVertex0, bluePointVertex0] at hlower hupper ⊢
  nlinarith [sq_nonneg (barC - 13866128436518096 / 10 ^ 16)]
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
namespace Besicovitch
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p₁ p₂ w₁ w₂ : E) (he : ‖e‖ = 1)
    (hp₁ : ‖p₁‖ ≤ 1) (hp₂ : ‖p₂‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
    (hw₂ : ‖w₂‖ ≤ 1)
    (hredSeparation : barC ≤ ‖p₁ - p₂‖)
    (hblueSeparation : barC ≤ ‖w₁ - w₂‖) :
    25 * ‖e - p₁ - w₁‖ + 19 * ‖e - p₂ - w₂‖ +
        (3 - 15 * barC) * ‖w₁‖ - (15 * barC + 3) * ‖w₂‖ -
        24 * barC * ‖p₂‖ + 95 * barC - 97 * barC ^ 2 - 6 < 0 := by
  have hmid₁ := midpoint_crossDistance_le e p₁ w₁
  have hmid₂ := midpoint_crossDistance_le e p₂ w₂
  have hred := redPointTangent_le e p₁ p₂ he hp₁ hp₂ hredSeparation
  have hblue := bluePointTangent_le e w₁ w₂ he hw₁ hw₂ hblueSeparation
  nlinarith [rootEdge_internal_polynomial_lt]
end Besicovitch
