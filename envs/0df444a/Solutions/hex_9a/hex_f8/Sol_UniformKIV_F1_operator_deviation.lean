-- Prove2me | solution 1 for UniformKIV.F1_operator_deviation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:48:33.951088+00:00
-- url     : https://prove2.me/submissions/cf052358-8005-4d6b-9ed9-0b20d83607f7

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.F1L

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma isUnit_add_smul (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {c : ℝ} (hc : 0 < c) :
    IsUnit (A + c • (1 : E →L[ℝ] E)) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := c.toNNReal)
    (Real.toNNReal_pos.2 hc) ?_
  intro x
  have h1 : ⟪(A + c • (1 : E →L[ℝ] E)) x, x⟫_ℝ = ⟪A x, x⟫_ℝ + c * ‖x‖ ^ 2 := by
    simp [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  rw [h1, Real.norm_eq_abs, abs_of_nonneg (by have := hpos x; positivity)]
  rw [Real.coe_toNNReal _ hc.le]
  nlinarith [hpos x]

lemma inverse_apply_cancel {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  have : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hu
  simpa using congrArg (fun F : E →L[ℝ] E => F x) this

lemma inverse_apply_of_eq {A : E →L[ℝ] E} (hu : IsUnit A) {x y : E} (h : A y = x) :
    Ring.inverse A x = y := by
  have : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hu
  have := congrArg (fun F : E →L[ℝ] E => F y) this
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
  rw [← h]; exact this

/-- Cauchy–Schwarz for a positive symmetric operator. -/
lemma cs_pos (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (x y : E) :
    ⟪A x, y⟫_ℝ ^ 2 ≤ ⟪A x, x⟫_ℝ * ⟪A y, y⟫_ℝ := by
  have key : ∀ t : ℝ, 0 ≤ ⟪A x, x⟫_ℝ + 2 * t * ⟪A x, y⟫_ℝ + t ^ 2 * ⟪A y, y⟫_ℝ := by
    intro t
    have := hpos (x + t • y)
    have e : ⟪A (x + t • y), x + t • y⟫_ℝ
        = ⟪A x, x⟫_ℝ + 2 * t * ⟪A x, y⟫_ℝ + t ^ 2 * ⟪A y, y⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [hsym y x, real_inner_comm (A x) y]
      ring
    linarith
  set a := ⟪A x, x⟫_ℝ
  set b := ⟪A x, y⟫_ℝ
  set c := ⟪A y, y⟫_ℝ
  have ha : 0 ≤ a := hpos x
  have hc : 0 ≤ c := hpos y
  by_cases hc0 : c = 0
  · have hb : b = 0 := by
      by_contra hb
      have h1 := key (-(a + 1) / (2 * b))
      have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
      rw [hc0, h2] at h1
      linarith
    rw [hb, hc0]; simp
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := key (-b / c)
    have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp; ring
    rw [h2] at h1
    have h3 : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hcp] at h3
    linarith

lemma apply_le_of_opNorm {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : E' →L[ℝ] F') {c : ℝ} (hc : ‖L‖ ≤ c)
    (x : E') : ‖L x‖ ≤ c * ‖x‖ :=
  (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

end General

/-! ## Generic resolvent calculus -/

section Gen

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `(A + μ)^{-1}`. -/
noncomputable def Rg (A : E →L[ℝ] E) (μ : ℝ) : E →L[ℝ] E :=
  Ring.inverse (A + μ • (1 : E →L[ℝ] E))

/-- `A` positive and symmetric. -/
def PosSym (A : E →L[ℝ] E) : Prop :=
  (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) ∧ ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ

/-- `B* (A+μ)^{-1} B`. -/
noncomputable def Tg (A : E →L[ℝ] E) (B : F →L[ℝ] E) (μ : ℝ) : F →L[ℝ] F :=
  ContinuousLinearMap.adjoint B ∘L Rg A μ ∘L B

/-- `(B* (A+μ)^{-1} B + λ)^{-1}`. -/
noncomputable def Tig (A : E →L[ℝ] E) (B : F →L[ℝ] E) (μ lam : ℝ) : F →L[ℝ] F :=
  Ring.inverse (Tg A B μ + lam • (1 : F →L[ℝ] F))

variable {A : E →L[ℝ] E} (hA : PosSym A) {μ : ℝ} (hμ : 0 < μ)
include hA hμ

lemma Rg_unit : IsUnit (A + μ • (1 : E →L[ℝ] E)) := isUnit_add_smul _ hA.1 hμ

lemma Rg_cancel (x : E) : A (Rg A μ x) + μ • Rg A μ x = x := by
  have := inverse_apply_cancel (Rg_unit hA hμ) x
  simpa [Rg] using this

lemma Rg_of_eq {x y : E} (h : A y + μ • y = x) : Rg A μ x = y :=
  inverse_apply_of_eq (Rg_unit hA hμ) (by simpa using h)

lemma Rg_sym (a b : E) : ⟪Rg A μ a, b⟫_ℝ = ⟪a, Rg A μ b⟫_ℝ := by
  have ha := Rg_cancel hA hμ a
  have hb := Rg_cancel hA hμ b
  set a' := Rg A μ a
  set b' := Rg A μ b
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [hA.2 a' b']

lemma Rg_inner_eq (y : E) :
    ⟪Rg A μ y, y⟫_ℝ = ⟪A (Rg A μ y), Rg A μ y⟫_ℝ + μ * ‖Rg A μ y‖ ^ 2 := by
  have h := Rg_cancel hA hμ y
  set g := Rg A μ y
  conv_lhs => rw [← h]
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]

lemma Rg_pos (y : E) : 0 ≤ ⟪Rg A μ y, y⟫_ℝ := by
  rw [Rg_inner_eq hA hμ]
  have := hA.1 (Rg A μ y)
  positivity

lemma Rg_norm_sq (y : E) : μ * ‖Rg A μ y‖ ^ 2 ≤ ⟪Rg A μ y, y⟫_ℝ := by
  rw [Rg_inner_eq hA hμ]
  have := hA.1 (Rg A μ y)
  linarith

lemma Rg_norm (y : E) : ‖Rg A μ y‖ ≤ ‖y‖ / μ := by
  have h1 := Rg_norm_sq hA hμ y
  have h2 := real_inner_le_norm (Rg A μ y) y
  rw [le_div_iff₀ hμ]
  set t := ‖Rg A μ y‖
  have ht : 0 ≤ t := norm_nonneg _
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul]; exact norm_nonneg _
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    nlinarith

lemma Rg_opNorm : ‖Rg A μ‖ ≤ 1 / μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [one_div_mul_eq_div]; exact Rg_norm hA hμ y

lemma Rg_quad (y : E) : ⟪Rg A μ y, y⟫_ℝ ≤ ‖y‖ ^ 2 / μ := by
  have h1 := real_inner_le_norm (Rg A μ y) y
  have h2 := Rg_norm hA hμ y
  calc ⟪Rg A μ y, y⟫_ℝ ≤ ‖Rg A μ y‖ * ‖y‖ := h1
    _ ≤ ‖y‖ / μ * ‖y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = ‖y‖ ^ 2 / μ := by ring

/-- Resolvent identity: `(A'+μ)^{-1} - (A+μ)^{-1} = (A+μ)^{-1}(A - A')(A'+μ)^{-1}`. -/
lemma Rg_sub {A' : E →L[ℝ] E} (hA' : PosSym A') (x : E) :
    Rg A' μ x - Rg A μ x = Rg A μ ((A - A') (Rg A' μ x)) := by
  have h' := Rg_cancel hA' hμ x
  set y := Rg A' μ x
  symm
  apply Rg_of_eq hA hμ
  have hlin : A (Rg A μ x) + μ • Rg A μ x = x := Rg_cancel hA hμ x
  rw [ContinuousLinearMap.sub_apply, map_sub, smul_sub]
  have e : A y - A (Rg A μ x) + (μ • y - μ • Rg A μ x) =
      A y + μ • y - (A (Rg A μ x) + μ • Rg A μ x) := by abel
  rw [e, hlin]
  conv_lhs => rw [← h']
  abel

/-- Bias bound from an AM–GM domination. -/
lemma bias_of_AM {B : F →L[ℝ] E} {κ : ℝ}
    (hAM : ∀ g d, 2 * ⟪B d, g⟫_ℝ ≤ ⟪A g, g⟫_ℝ + κ ^ 2 * ‖d‖ ^ 2) (d : F) :
    ⟪B d, Rg A μ (B d)⟫_ℝ ≤ κ ^ 2 * ‖d‖ ^ 2 := by
  have e := Rg_inner_eq hA hμ (B d)
  have h := hAM (Rg A μ (B d)) d
  rw [real_inner_comm] at e
  have : 0 ≤ μ * ‖Rg A μ (B d)‖ ^ 2 := by positivity
  linarith

lemma Rg_bias {B : F →L[ℝ] E} {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ d, ⟪B d, Rg A μ (B d)⟫_ℝ ≤ κ ^ 2 * ‖d‖ ^ 2) (d : F) :
    ‖Rg A μ (B d)‖ ≤ κ * ‖d‖ / Real.sqrt μ := by
  have h1 := Rg_norm_sq hA hμ (B d)
  have h2 := hb d
  rw [real_inner_comm] at h2
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  rw [le_div_iff₀ hs]
  have hsq : (‖Rg A μ (B d)‖ * Real.sqrt μ) ^ 2 ≤ (κ * ‖d‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ.le]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

lemma Tg_inner (B : F →L[ℝ] E) (w x : F) : ⟪w, Tg A B μ x⟫_ℝ = ⟪B w, Rg A μ (B x)⟫_ℝ := by
  unfold Tg
  simp [ContinuousLinearMap.adjoint_inner_right]

lemma Tg_posSym (B : F →L[ℝ] E) : PosSym (Tg A B μ) := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [real_inner_comm, Tg_inner hA hμ, real_inner_comm]; exact Rg_pos hA hμ _
  · rw [real_inner_comm, Tg_inner hA hμ, Tg_inner hA hμ, ← Rg_sym hA hμ, real_inner_comm]

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

lemma Tig_cancel (B : F →L[ℝ] E) (x : F) :
    Tg A B μ (Tig A B μ lam x) + lam • Tig A B μ lam x = x := by
  have := inverse_apply_cancel (isUnit_add_smul _ (Tg_posSym hA hμ B).1 hlam) x
  simpa [Tig] using this

lemma Tig_coercive (B : F →L[ℝ] E) (h : F) :
    lam * ‖Tig A B μ lam h‖ ^ 2 + ⟪Tg A B μ (Tig A B μ lam h), Tig A B μ lam h⟫_ℝ =
      ⟪Tig A B μ lam h, h⟫_ℝ := by
  have hh := Tig_cancel hA hμ hlam B h
  set g := Tig A B μ lam h
  conv_rhs => rw [← hh]
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]; ring

lemma Tig_norm (B : F →L[ℝ] E) (h : F) : ‖Tig A B μ lam h‖ ≤ ‖h‖ / lam := by
  have e := Tig_coercive hA hμ hlam B h
  have hp := (Tg_posSym hA hμ B).1 (Tig A B μ lam h)
  have hcs := real_inner_le_norm (Tig A B μ lam h) h
  rw [le_div_iff₀ hlam]
  set t := ‖Tig A B μ lam h‖
  have ht : 0 ≤ t := norm_nonneg _
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul]; exact norm_nonneg _
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    nlinarith

lemma Tig_sym (B : F →L[ℝ] E) (a b : F) :
    ⟪Tig A B μ lam a, b⟫_ℝ = ⟪a, Tig A B μ lam b⟫_ℝ := by
  have ha := Tig_cancel hA hμ hlam B a
  have hb := Tig_cancel hA hμ hlam B b
  set a' := Tig A B μ lam a
  set b' := Tig A B μ lam b
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [(Tg_posSym hA hμ B).2 a' b']

/-- Lemma B.3: `‖T^{-1} B* R u‖ ≤ ⟪u, R u⟫^{1/2} / (2 √λ)`. -/
lemma B3 (B : F →L[ℝ] E) (u : E) :
    ‖Tig A B μ lam (ContinuousLinearMap.adjoint B (Rg A μ u))‖ ≤
      Real.sqrt ⟪Rg A μ u, u⟫_ℝ / (2 * Real.sqrt lam) := by
  set x := Tig A B μ lam (ContinuousLinearMap.adjoint B (Rg A μ u))
  have e : lam * ‖x‖ ^ 2 + ⟪Tg A B μ x, x⟫_ℝ =
      ⟪x, ContinuousLinearMap.adjoint B (Rg A μ u)⟫_ℝ :=
    Tig_coercive hA hμ hlam B (ContinuousLinearMap.adjoint B (Rg A μ u))
  rw [ContinuousLinearMap.adjoint_inner_right] at e
  have hq : ⟪Tg A B μ x, x⟫_ℝ = ⟪Rg A μ (B x), B x⟫_ℝ := by
    rw [real_inner_comm, Tg_inner hA hμ, real_inner_comm]
  rw [hq] at e
  set w2 := ⟪Rg A μ u, u⟫_ℝ
  set q2 := ⟪Rg A μ (B x), B x⟫_ℝ
  have hw : 0 ≤ w2 := Rg_pos hA hμ u
  have hq0 : 0 ≤ q2 := Rg_pos hA hμ _
  have hcs := cs_pos (Rg A μ) (Rg_pos hA hμ) (Rg_sym hA hμ) u (B x)
  set c := ⟪Rg A μ u, B x⟫_ℝ
  have hc : ⟪B x, Rg A μ u⟫_ℝ = c := real_inner_comm _ _
  rw [hc] at e
  set a := Real.sqrt w2
  set b := Real.sqrt q2
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = w2 := Real.sq_sqrt hw
  have hb2 : b ^ 2 = q2 := Real.sq_sqrt hq0
  have hcab : c ≤ a * b := by
    have : c ^ 2 ≤ (a * b) ^ 2 := by rw [mul_pow, ha2, hb2]; exact hcs
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  have hx : lam * ‖x‖ ^ 2 ≤ a ^ 2 / 4 := by nlinarith [sq_nonneg (a / 2 - b)]
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  rw [le_div_iff₀ (by positivity)]
  have hsq : (‖x‖ * (2 * Real.sqrt lam)) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hlam.le]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) ha two_ne_zero).1 hsq

lemma B3' (B : F →L[ℝ] E) (u : E) :
    ‖Tig A B μ lam (ContinuousLinearMap.adjoint B (Rg A μ u))‖ ≤
      ‖u‖ / (2 * Real.sqrt (lam * μ)) := by
  refine (B3 hA hμ hlam B u).trans ?_
  have h1 : Real.sqrt ⟪Rg A μ u, u⟫_ℝ ≤ ‖u‖ / Real.sqrt μ := by
    rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_div' _ hμ.le]
    exact Real.sqrt_le_sqrt (Rg_quad hA hμ u)
  rw [Real.sqrt_mul hlam.le]
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  calc Real.sqrt ⟪Rg A μ u, u⟫_ℝ / (2 * Real.sqrt lam)
      ≤ ‖u‖ / Real.sqrt μ / (2 * Real.sqrt lam) := by gcongr
    _ = ‖u‖ / (2 * (Real.sqrt lam * Real.sqrt μ)) := by field_simp

lemma Tig_opNorm (B : F →L[ℝ] E) : ‖Tig A B μ lam‖ ≤ 1 / lam := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [one_div_mul_eq_div]; exact Tig_norm hA hμ hlam B y


end Gen

section GenE10

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Generic Lemma E.10 (deterministic operator deviation). -/
lemma E10_gen {A A' : E →L[ℝ] E} (hA : PosSym A) (hA' : PosSym A') {B B' : F →L[ℝ] E}
    {μ lam κx κ γ1 γz δz : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hκx : 0 ≤ κx)
    (hb : ∀ d, ⟪B d, Rg A μ (B d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2)
    (hb' : ∀ d, ⟪B' d, Rg A' μ (B' d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2)
    (hB' : ‖B'‖ ≤ κ) (h1 : ‖B' - B‖ ≤ γ1) (hz : ‖A' - A‖ ≤ γz)
    (hδ : ‖Rg A μ ∘L (A' - A)‖ ≤ δz) :
    ‖Tig A B μ lam ∘L (Tg A' B' μ - Tg A B μ)‖ ≤
      (κ * δz * γ1 + γ1 ^ 2) / (lam * μ) + γz * κx / (2 * Real.sqrt lam * μ) +
        γ1 / (2 * Real.sqrt (lam * μ)) + γ1 * κx / (lam * Real.sqrt μ) := by
  have hγ1 : 0 ≤ γ1 := (norm_nonneg _).trans h1
  have hγz : 0 ≤ γz := (norm_nonneg _).trans hz
  have hδz : 0 ≤ δz := (norm_nonneg _).trans hδ
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hB'
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hslm : 0 < Real.sqrt (lam * μ) := Real.sqrt_pos.2 (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  set R := Rg A μ
  set R' := Rg A' μ
  set Ti := Tig A B μ lam
  set C := ContinuousLinearMap.adjoint (B' - B)
  set Bs := ContinuousLinearMap.adjoint B
  set v := R' (B' h)
  set w := R ((A - A') v)
  have hadj : ContinuousLinearMap.adjoint B' = Bs + C := by
    simp only [Bs, C, map_sub]; abel
  have hv : v = R ((B' - B) h) + R (B h) + w := by
    have e1 : v - R (B' h) = w := Rg_sub hA hμ hA' (B' h)
    have e2 : R (B' h) = R ((B' - B) h) + R (B h) := by
      rw [← map_add, ContinuousLinearMap.sub_apply, sub_add_cancel]
    rw [← e2]; exact sub_eq_iff_eq_add'.1 e1
  have key : (Ti ∘L (Tg A' B' μ - Tg A B μ)) h =
      Ti (C w) + Ti (C (R ((B' - B) h))) + Ti (C (R (B h))) + Ti (Bs w) +
        Ti (Bs (R ((B' - B) h))) := by
    have e : (Tg A' B' μ - Tg A B μ) h = ContinuousLinearMap.adjoint B' v - Bs (R (B h)) := rfl
    rw [ContinuousLinearMap.comp_apply, e, hadj, hv]
    simp only [ContinuousLinearMap.add_apply, map_add, map_sub]
    abel
  -- elementary bounds
  have hTi : ∀ y, ‖Ti y‖ ≤ ‖y‖ / lam := Tig_norm hA hμ hlam B
  have hC : ∀ y, ‖C y‖ ≤ γ1 * ‖y‖ := fun y => by
    refine apply_le_of_opNorm C ?_ y
    rw [show ‖C‖ = ‖B' - B‖ from ContinuousLinearMap.adjoint.norm_map _]; exact h1
  have hR : ∀ y, ‖R y‖ ≤ ‖y‖ / μ := Rg_norm hA hμ
  have hRd : ∀ y, ‖R ((A - A') y)‖ ≤ δz * ‖y‖ := fun y => by
    have e : (A - A') y = -((A' - A) y) := by simp
    rw [e, map_neg, norm_neg]
    exact apply_le_of_opNorm (R ∘L (A' - A)) hδ y
  have hv1 : ‖v‖ ≤ κ * ‖h‖ / μ := by
    refine (Rg_norm hA' hμ _).trans ?_
    gcongr; exact apply_le_of_opNorm B' hB' h
  have hv2 : ‖v‖ ≤ κx * ‖h‖ / Real.sqrt μ := Rg_bias hA' hμ hκx hb' h
  have hdB : ‖(B' - B) h‖ ≤ γ1 * ‖h‖ := apply_le_of_opNorm _ h1 h
  have hdA : ∀ y, ‖(A - A') y‖ ≤ γz * ‖y‖ := fun y => by
    have e : (A - A') y = -((A' - A) y) := by simp
    rw [e, norm_neg]; exact apply_le_of_opNorm _ hz y
  have n1 : ‖Ti (C w)‖ ≤ κ * δz * γ1 / (lam * μ) * ‖h‖ := by
    calc ‖Ti (C w)‖ ≤ ‖C w‖ / lam := hTi _
      _ ≤ γ1 * (δz * (κ * ‖h‖ / μ)) / lam := by
          gcongr
          exact (hC w).trans (mul_le_mul_of_nonneg_left ((hRd v).trans
            (mul_le_mul_of_nonneg_left hv1 hδz)) hγ1)
      _ = κ * δz * γ1 / (lam * μ) * ‖h‖ := by field_simp
  have n2 : ‖Ti (C (R ((B' - B) h)))‖ ≤ γ1 ^ 2 / (lam * μ) * ‖h‖ := by
    calc ‖Ti (C (R ((B' - B) h)))‖ ≤ ‖C (R ((B' - B) h))‖ / lam := hTi _
      _ ≤ γ1 * ((γ1 * ‖h‖) / μ) / lam := by
          gcongr
          exact (hC _).trans (mul_le_mul_of_nonneg_left ((hR _).trans
            (by gcongr)) hγ1)
      _ = γ1 ^ 2 / (lam * μ) * ‖h‖ := by field_simp
  have n3 : ‖Ti (C (R (B h)))‖ ≤ γ1 * κx / (lam * Real.sqrt μ) * ‖h‖ := by
    calc ‖Ti (C (R (B h)))‖ ≤ ‖C (R (B h))‖ / lam := hTi _
      _ ≤ γ1 * (κx * ‖h‖ / Real.sqrt μ) / lam := by
          gcongr
          exact (hC _).trans (mul_le_mul_of_nonneg_left (Rg_bias hA hμ hκx hb h) hγ1)
      _ = γ1 * κx / (lam * Real.sqrt μ) * ‖h‖ := by field_simp
  have n4 : ‖Ti (Bs w)‖ ≤ γz * κx / (2 * Real.sqrt lam * μ) * ‖h‖ := by
    calc ‖Ti (Bs w)‖ ≤ ‖(A - A') v‖ / (2 * Real.sqrt (lam * μ)) := B3' hA hμ hlam B _
      _ ≤ γz * (κx * ‖h‖ / Real.sqrt μ) / (2 * Real.sqrt (lam * μ)) := by
          gcongr
          exact (hdA v).trans (mul_le_mul_of_nonneg_left hv2 hγz)
      _ = γz * κx / (2 * Real.sqrt lam * μ) * ‖h‖ := by
          rw [Real.sqrt_mul hlam.le]
          field_simp
          rw [Real.sq_sqrt hμ.le]
  have n5 : ‖Ti (Bs (R ((B' - B) h)))‖ ≤ γ1 / (2 * Real.sqrt (lam * μ)) * ‖h‖ := by
    calc ‖Ti (Bs (R ((B' - B) h)))‖ ≤ ‖(B' - B) h‖ / (2 * Real.sqrt (lam * μ)) :=
          B3' hA hμ hlam B _
      _ ≤ γ1 * ‖h‖ / (2 * Real.sqrt (lam * μ)) := by gcongr
      _ = γ1 / (2 * Real.sqrt (lam * μ)) * ‖h‖ := by ring
  rw [key]
  have t1 := norm_add_le (Ti (C w) + Ti (C (R ((B' - B) h))) + Ti (C (R (B h))) + Ti (Bs w))
    (Ti (Bs (R ((B' - B) h))))
  have t2 := norm_add_le (Ti (C w) + Ti (C (R ((B' - B) h))) + Ti (C (R (B h)))) (Ti (Bs w))
  have t3 := norm_add_le (Ti (C w) + Ti (C (R ((B' - B) h)))) (Ti (C (R (B h))))
  have t4 := norm_add_le (Ti (C w)) (Ti (C (R ((B' - B) h))))
  have hsum : ((κ * δz * γ1 + γ1 ^ 2) / (lam * μ) + γz * κx / (2 * Real.sqrt lam * μ) +
        γ1 / (2 * Real.sqrt (lam * μ)) + γ1 * κx / (lam * Real.sqrt μ)) * ‖h‖ =
      κ * δz * γ1 / (lam * μ) * ‖h‖ + γ1 ^ 2 / (lam * μ) * ‖h‖ +
        γ1 * κx / (lam * Real.sqrt μ) * ‖h‖ + γz * κx / (2 * Real.sqrt lam * μ) * ‖h‖ +
        γ1 / (2 * Real.sqrt (lam * μ)) * ‖h‖ := by ring
  rw [hsum]
  linarith

end GenE10

end UniformKIV.F1L

namespace UniformKIV.F1L

section Outer

variable {Ω : Type*} [MeasurableSpace Ω] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma outer_apply (x : F) (y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x : F) (y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : F × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma integrable_outer (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → F} {g : Ω → E}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) {a b : ℝ}
    (hfa : ∀ᵐ o ∂P, ‖f o‖ ≤ a) (hgb : ∀ᵐ o ∂P, ‖g o‖ ≤ b) :
    Integrable (fun o => outer (f o) (g o)) P := by
  have hm : AEStronglyMeasurable (fun o => outer (f o) (g o)) P :=
    continuous_outer.comp_aestronglyMeasurable (hf.prodMk hg)
  refine Integrable.of_bound (C := a * b) hm ?_
  filter_upwards [hfa, hgb] with o h1 h2
  refine (norm_outer_le _ _).trans ?_
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

lemma inner_integral_outer (P : Measure Ω) {f : Ω → F} {g : Ω → E}
    (hint : Integrable (fun o => outer (f o) (g o)) P) (y : F) (x : E) :
    ⟪y, (∫ o, outer (f o) (g o) ∂P) x⟫_ℝ = ∫ o, ⟪y, f o⟫_ℝ * ⟪g o, x⟫_ℝ ∂P := by
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun o => outer (f o) (g o) x) P :=
    (ContinuousLinearMap.apply ℝ F x).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; ext o
  rw [outer_apply, inner_smul_right, mul_comm]

end Outer

section Model

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

lemma psi_aesm (hM : Standing M κx κz σbar) :
    AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1) M.P :=
  (hM.2.1.comp (measurable_fst.comp measurable_snd)).stronglyMeasurable.aestronglyMeasurable

lemma phi_aesm (hM : Standing M κx κz σbar) :
    AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1) M.P :=
  (hM.2.2.1.comp measurable_fst).stronglyMeasurable.aestronglyMeasurable

lemma psi_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖M.ψ o.2.1‖ ≤ κx :=
  Filter.Eventually.of_forall fun o => hM.2.2.2.2.2.2.1 _

lemma phi_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖M.ϕ o.1‖ ≤ κz :=
  Filter.Eventually.of_forall fun o => hM.2.2.2.2.2.2.2.1 _

lemma inner_Sz (hM : Standing M κx κz σbar) (a b : Hz) :
    ⟪a, Sz M b⟫_ℝ = ∫ o, ⟪a, M.ϕ o.1⟫_ℝ * ⟪M.ϕ o.1, b⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (phi_aesm M hM) (phi_aesm M hM)
    (phi_bdd M hM) (phi_bdd M hM)) a b

lemma inner_S (hM : Standing M κx κz σbar) (g : Hz) (x : Hx) :
    ⟪g, S M x⟫_ℝ = ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, x⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (phi_aesm M hM) (psi_aesm M hM)
    (phi_bdd M hM) (psi_bdd M hM)) g x

lemma Sz_posSym (hM : Standing M κx κz σbar) : PosSym (Sz M) := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · rw [real_inner_comm, inner_Sz M hM]
    refine integral_nonneg fun o => ?_
    simp only [Pi.zero_apply]
    rw [real_inner_comm (M.ϕ o.1) a]; exact mul_self_nonneg _
  · rw [real_inner_comm, inner_Sz M hM, inner_Sz M hM]
    congr 1; ext o; rw [real_inner_comm b, real_inner_comm a]; ring

/-- Population AM–GM domination `2⟪S d, g⟫ ≤ ⟪S_z g, g⟫ + κx²‖d‖²`. -/
lemma pop_AM (hM : Standing M κx κz σbar) (y : Hz) (d : Hx) :
    2 * ⟪S M d, y⟫_ℝ ≤ ⟪Sz M y, y⟫_ℝ + κx ^ 2 * ‖d‖ ^ 2 := by
  have := hM.1
  have hA : ⟪y, S M d⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ ∂M.P := inner_S M hM y d
  have hQ : ⟪y, Sz M y⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM y y]; congr 1; funext o; rw [real_inner_comm (M.ϕ o.1) y, sq]
  have hm1 : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ) :=
    (measurable_const.inner hM.2.2.1).comp measurable_fst
  have hm2 : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, d⟫_ℝ) :=
    (hM.2.1.inner measurable_const).comp (measurable_fst.comp measurable_snd)
  have hb1 : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪y, M.ϕ o.1⟫_ℝ| ≤ ‖y‖ * κz := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hb2 : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪M.ψ o.2.1, d⟫_ℝ| ≤ κx * ‖d‖ := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hb22 : ∀ o : 𝒵 × 𝒳 × ℝ, ⟪M.ψ o.2.1, d⟫_ℝ ^ 2 ≤ (κx * ‖d‖) ^ 2 := fun o => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb2 o) 2
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ o, |f o| ≤ C) →
      Integrable f M.P := by
    intro f hf C hb
    refine Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall ?_)
    intro o; rw [Real.norm_eq_abs]; exact hb o
  have iab : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ) M.P := by
    refine intb _ (hm1.mul hm2) (‖y‖ * κz * (κx * ‖d‖)) fun o => ?_
    rw [abs_mul]
    exact mul_le_mul (hb1 o) (hb2 o) (abs_nonneg _) ((abs_nonneg _).trans (hb1 o))
  have ia2 : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ ^ 2) M.P := by
    refine intb _ (hm1.pow_const 2) ((‖y‖ * κz) ^ 2) fun o => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb1 o) 2
  have ib2 : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, d⟫_ℝ ^ 2) M.P := by
    refine intb _ (hm2.pow_const 2) ((κx * ‖d‖) ^ 2) fun o => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb2 o) 2
  have h2ab : ∫ o, 2 * (⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ) ∂M.P ≤
      ∫ o, (⟪y, M.ϕ o.1⟫_ℝ ^ 2 + ⟪M.ψ o.2.1, d⟫_ℝ ^ 2) ∂M.P :=
    integral_mono (iab.const_mul 2) (ia2.add ib2) fun o => by
      nlinarith [sq_nonneg (⟪y, M.ϕ o.1⟫_ℝ - ⟪M.ψ o.2.1, d⟫_ℝ)]
  have hb2i : ∫ o, ⟪M.ψ o.2.1, d⟫_ℝ ^ 2 ∂M.P ≤ (κx * ‖d‖) ^ 2 := by
    have := integral_mono ib2 (integrable_const ((κx * ‖d‖) ^ 2)) hb22
    simpa [integral_const, probReal_univ] using this
  rw [integral_const_mul, integral_add ia2 ib2, ← hA, ← hQ] at h2ab
  rw [real_inner_comm y (S M d), real_inner_comm y (Sz M y)]
  nlinarith

/-! ### Empirical operators -/

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma SzHat_inner (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (x y : Hz) :
    ⟪SzHat M n D x, y⟫_ℝ = (n : ℝ)⁻¹ * ∑ i, ⟪M.ϕ (D i).1, x⟫_ℝ * ⟪M.ϕ (D i).1, y⟫_ℝ := by
  simp only [SzHat, Szi, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    outer_apply, inner_smul_left, sum_inner, RCLike.conj_to_real]

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma SHat_inner (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (d : Hx) (g : Hz) :
    ⟪SHat M n D d, g⟫_ℝ = (n : ℝ)⁻¹ * ∑ i, ⟪M.ψ (D i).2.1, d⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ := by
  simp only [SHat, Si, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    outer_apply, inner_smul_left, sum_inner, RCLike.conj_to_real]

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma SzHat_posSym (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) : PosSym (SzHat M n D) := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · rw [SzHat_inner]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  · rw [real_inner_comm (SzHat M n D b) a, SzHat_inner, SzHat_inner]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma emp_AM [MeasurableSpace Hx] [MeasurableSpace Hz] (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ) (g : Hz) (d : Hx) :
    2 * ⟪SHat M n D d, g⟫_ℝ ≤ ⟪SzHat M n D g, g⟫_ℝ + κx ^ 2 * ‖d‖ ^ 2 := by
  rw [SHat_inner, SzHat_inner]
  set K := κx ^ 2 * ‖d‖ ^ 2
  have hpt : ∀ i : Fin n, 2 * (⟪M.ψ (D i).2.1, d⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ) ≤
      ⟪M.ϕ (D i).1, g⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ + K := fun i => by
    have hb : |⟪M.ψ (D i).2.1, d⟫_ℝ| ≤ κx * ‖d‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.1 _)
        (norm_nonneg _))
    have hb2 : ⟪M.ψ (D i).2.1, d⟫_ℝ ^ 2 ≤ K := by
      rw [← sq_abs]; calc |⟪M.ψ (D i).2.1, d⟫_ℝ| ^ 2 ≤ (κx * ‖d‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = K := by ring
    nlinarith [sq_nonneg (⟪M.ψ (D i).2.1, d⟫_ℝ - ⟪M.ϕ (D i).1, g⟫_ℝ)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hNi : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hN.ne'
  have h2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN.le)
  calc 2 * ((n : ℝ)⁻¹ * ∑ i, ⟪M.ψ (D i).2.1, d⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ)
      = (n : ℝ)⁻¹ * (2 * ∑ i, ⟪M.ψ (D i).2.1, d⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ) := by ring
    _ ≤ (n : ℝ)⁻¹ * (∑ i, ⟪M.ϕ (D i).1, g⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ + n * K) := h2
    _ = (n : ℝ)⁻¹ * ∑ i, ⟪M.ϕ (D i).1, g⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ + ((n : ℝ)⁻¹ * n) * K := by
        ring
    _ = _ := by rw [hNi, one_mul]

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma SHat_norm [MeasurableSpace Hx] [MeasurableSpace Hz] (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ) : ‖SHat M n D‖ ≤ κx * κz := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  unfold SHat
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hN.le)]
  have h1 : ‖∑ i, Si M (D i)‖ ≤ ∑ _i : Fin n, κx * κz := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_outer_le _ _).trans ?_
    rw [mul_comm κx]
    exact mul_le_mul (hM.2.2.2.2.2.2.2.1 _) (hM.2.2.2.2.2.2.1 _) (norm_nonneg _) hM.2.2.2.2.1.le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc (n : ℝ)⁻¹ * ‖∑ i, Si M (D i)‖ ≤ (n : ℝ)⁻¹ * (n * (κx * κz)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN.le)
    _ = κx * κz := by field_simp

end Model

end UniformKIV.F1L

open UniformKIV UniformKIV.F1L in
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (μ lam η : ℝ) (hμ : 0 < μ) (hlam : 0 < lam)
    (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (hγ1 : ‖SHat M n D - S M‖ ≤ gt1 κx κz n η)
    (hγz : ‖SzHat M n D - Sz M‖ ≤ gtz κz n η)
    (hδz : ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ deltaZ M κz n μ η) :
    ‖TmlInv M μ lam ∘L (TmuHat M n D μ - Tmu M μ)‖ ≤ deltaOp M κx κz n μ lam η := by
  have hA := Sz_posSym M hM
  have hA' := SzHat_posSym M n D
  have hb : ∀ d, ⟪S M d, Rg (Sz M) μ (S M d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 :=
    bias_of_AM hA hμ (fun g d => pop_AM M hM g d)
  have hb' : ∀ d, ⟪SHat M n D d, Rg (SzHat M n D) μ (SHat M n D d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 :=
    bias_of_AM hA' hμ (fun g d => emp_AM M hM n hn D g d)
  have key := E10_gen hA hA' hμ hlam hM.2.2.2.1.le hb hb' (SHat_norm M hM n hn D) hγ1 hγz hδz
  exact key
