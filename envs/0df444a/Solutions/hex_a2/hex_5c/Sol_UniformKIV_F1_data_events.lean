-- Prove2me | solution 1 for UniformKIV.F1_data_events
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:03:49.671259+00:00
-- url     : https://prove2.me/submissions/909a6d02-74ab-467e-996e-09502a48cad3

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates
import Definitions.hex_7e.hex_90.Def_UniformKIV_F1Events
import Theorems.hex_8b.hex_ae.Thm_SupportVectorMachines_Concentration_theorem_6_14_bernstein_hilbert_space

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


namespace UniformKIV.DE

section Alg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic form of a diagonal family. -/
lemma quad_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (B : E →L[ℝ] E) (g : ι → E) (μ : ι → ℝ)
    (hB : ∀ l l', ⟪g l, B (g l')⟫_ℝ = if l = l' then μ l else 0) (c : ι → ℝ) :
    ⟪∑ l, c l • g l, B (∑ l, c l • g l)⟫_ℝ = ∑ l, c l ^ 2 * μ l := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_sum]
  simp only [map_smul, inner_smul_left, inner_smul_right, hB, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, conj_trivial]
  ring

lemma pyth {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) (x : E) :
    ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 = ‖x‖ ^ 2 - ∑ j, ⟪v j, x⟫_ℝ ^ 2 := by
  have h1 : ⟪x, ∑ j, ⟪v j, x⟫_ℝ • v j⟫_ℝ = ∑ j, ⟪v j, x⟫_ℝ ^ 2 := by
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, real_inner_comm, sq]
  have h2 : ‖∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 = ∑ j, ⟪v j, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  rw [norm_sub_sq_real, h1, h2]; ring

/-- Spectral decomposition of the compression of a symmetric operator to a finite-dimensional
subspace. -/
lemma spectral [CompleteSpace E] (A : E →L[ℝ] E) (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] :
    ∃ (N : ℕ) (g : Fin N → E) (μ : Fin N → ℝ),
      Orthonormal ℝ g ∧ Antitone μ ∧
      (∀ l l', ⟪g l, A (g l')⟫_ℝ = if l = l' then μ l else 0) ∧
      ∀ x, ‖(W.orthogonalProjectionOnto x : E)‖ ^ 2 = ∑ l, ⟪g l, x⟫_ℝ ^ 2 := by
  classical
  let T : W →ₗ[ℝ] W := (W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL).toLinearMap
  have hTa : ∀ y z : W, ⟪T y, z⟫_ℝ = ⟪A y, (z : E)⟫_ℝ := fun y z =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z (A y)
  have hT : T.IsSymmetric := by
    intro y z
    calc ⟪T y, z⟫_ℝ = ⟪A y, (z : E)⟫_ℝ := hTa y z
      _ = ⟪(y : E), A z⟫_ℝ := hA _ _
      _ = ⟪A z, (y : E)⟫_ℝ := real_inner_comm _ _
      _ = ⟪T z, y⟫_ℝ := (hTa z y).symm
      _ = ⟪y, T z⟫_ℝ := real_inner_comm _ _
  let u := hT.eigenvectorBasis rfl
  refine ⟨Module.finrank ℝ W, fun l => (u l : E), hT.eigenvalues rfl, ?_, hT.eigenvalues_antitone rfl, ?_, ?_⟩
  · exact u.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  · intro l l'
    have h1 : ⟪(u l : E), A (u l')⟫_ℝ = ⟪u l, T (u l')⟫_ℝ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u l) (A (u l'))).symm
    rw [h1, hT.apply_eigenvectorBasis, inner_smul_right, orthonormal_iff_ite.1 u.orthonormal]
    split_ifs with h
    · subst h; simp
    · simp
  · intro x
    have h2 : ‖(W.orthogonalProjectionOnto x : E)‖ = ‖W.orthogonalProjectionOnto x‖ := rfl
    rw [h2, ← u.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- Courant–Fischer: a unit vector orthogonal to `V` in the span of the top `i+1` vectors. -/
lemma exists_unit (A : E →L[ℝ] E) {n : ℕ} {g : Fin n → E} (hg : Orthonormal ℝ g)
    {μ : Fin n → ℝ} (hμ : Antitone μ)
    (hdiag : ∀ l l', ⟪g l, A (g l')⟫_ℝ = if l = l' then μ l else 0) (i : Fin n)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V < i + 1) :
    ∃ x : E, x ∈ Vᗮ ∧ ‖x‖ = 1 ∧ μ i ≤ ⟪x, A x⟫_ℝ := by
  classical
  have hk : (i : ℕ) + 1 ≤ n := i.2
  set g' : Fin ((i : ℕ) + 1) → E := fun l => g (Fin.castLE hk l) with hg'def
  have hg' : Orthonormal ℝ g' := hg.comp _ (Fin.castLE_injective hk)
  have hdiag' : ∀ l l', ⟪g' l, A (g' l')⟫_ℝ = if l = l' then μ (Fin.castLE hk l) else 0 := by
    intro l l'
    rw [hg'def]
    simp only
    rw [hdiag]
    by_cases h : l = l'
    · subst h; simp
    · rw [if_neg ((Fin.castLE_injective hk).ne h), if_neg h]
  let φ : (Fin ((i : ℕ) + 1) → ℝ) →ₗ[ℝ] V :=
    V.orthogonalProjectionOnto.toLinearMap ∘ₗ Fintype.linearCombination ℝ g'
  have hker : LinearMap.ker φ ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fin_fun]; exact hV)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  set y : E := ∑ l, c l • g' l with hy
  have hyV : y ∈ Vᗮ := by
    have : V.orthogonalProjectionOnto y = 0 := hc
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.1 this
  have hyy : ‖y‖ ^ 2 = ∑ l, c l ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hy, hg'.inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  have hyA : ⟪y, A y⟫_ℝ = ∑ l, c l ^ 2 * μ (Fin.castLE hk l) :=
    quad_sum A g' (fun l => μ (Fin.castLE hk l)) hdiag' c
  obtain ⟨l0, hl0⟩ : ∃ l, c l ≠ 0 := by
    by_contra hcon; push_neg at hcon
    exact hc0 (funext hcon)
  have hs : 0 < ∑ l, c l ^ 2 :=
    lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun l => c l ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ l0))
  have hyn : 0 < ‖y‖ := by
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [← h] at hyy; nlinarith
    · exact h
  have hge : μ i * ∑ l, c l ^ 2 ≤ ⟪y, A y⟫_ℝ := by
    rw [hyA, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hle : Fin.castLE hk l ≤ i := by
      rw [Fin.le_iff_val_le_val, Fin.coe_castLE]; omega
    have := hμ hle
    nlinarith [sq_nonneg (c l)]
  refine ⟨‖y‖⁻¹ • y, Submodule.smul_mem _ _ hyV, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
  · rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    have e1 : ‖y‖⁻¹ * (‖y‖⁻¹ * ⟪y, A y⟫_ℝ) = ⟪y, A y⟫_ℝ / ‖y‖ ^ 2 := by
      field_simp
    rw [e1, le_div_iff₀ (by positivity), hyy]
    exact hge

lemma cf (A : E →L[ℝ] E) {n : ℕ} {g : Fin n → E} (hg : Orthonormal ℝ g)
    {μ : Fin n → ℝ} (hμ : Antitone μ)
    (hdiag : ∀ l l', ⟪g l, A (g l')⟫_ℝ = if l = l' then μ l else 0) (i : Fin n) :
    μ i ≤ eigenvalue A (i + 1) := by
  classical
  unfold eigenvalue
  haveI : Nonempty {V : Submodule ℝ E //
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ (i : ℕ) + 1} :=
    ⟨⟨⊥, inferInstance, by simp⟩⟩
  refine le_ciInf fun V => ?_
  haveI := V.2.1
  obtain ⟨x, hxV, hx1, hxA⟩ := exists_unit A hg hμ hdiag i V.1 (by have := V.2.2; omega)
  have hbdd : BddAbove (Set.range fun x : {x : E // x ∈ V.1ᗮ ∧ ‖x‖ = 1} =>
      ⟪(x : E), A x⟫_ℝ) := by
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc ⟪(x : E), A x⟫_ℝ ≤ ‖(x : E)‖ * ‖A x‖ := real_inner_le_norm _ _
      _ ≤ ‖(x : E)‖ * (‖A‖ * ‖(x : E)‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ := by rw [x.2.2]; ring
  exact le_ciSup_of_le hbdd ⟨x, hxV, hx1⟩ hxA

/-- Greedy Ky Fan step: partial sums of Courant–Fischer eigenvalues of a positive operator are
dominated, up to `δ`, by the quadratic form summed over an orthonormal finite set. -/
lemma greedy [CompleteSpace E] (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) :
    ∀ N : ℕ, ∀ δ > (0 : ℝ), ∃ s : Finset E, Orthonormal ℝ (Subtype.val : ↥(s : Set E) → E) ∧
      s.card ≤ N ∧
      ∑ i ∈ Finset.range N, eigenvalue A (i + 1) ≤ ∑ v ∈ s, ⟪v, A v⟫_ℝ + δ := by
  classical
  have hsup0 : ∀ V : Submodule ℝ E,
      0 ≤ ⨆ x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ :=
    fun V => Real.iSup_nonneg fun x => hpos _
  intro N
  induction N with
  | zero =>
    intro δ hδ
    refine ⟨∅, ?_, by simp, ?_⟩
    · rw [orthonormal_subtype_iff_ite]; simp
    · simp; exact hδ.le
  | succ N ih =>
    intro δ hδ
    obtain ⟨s, hs, hcard, hsum⟩ := ih (δ / 2) (by positivity)
    set V : Submodule ℝ E := Submodule.span ℝ (s : Set E) with hV
    have hfr : Module.finrank ℝ V + 1 ≤ N + 1 := by
      have := finrank_span_finset_le_card (R := ℝ) s
      have : Module.finrank ℝ V ≤ s.card := this
      omega
    have hfd : FiniteDimensional ℝ V := FiniteDimensional.span_finset ℝ s
    set S := ⨆ x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ with hS
    have hνS : eigenvalue A (N + 1) ≤ S := by
      unfold eigenvalue
      refine ciInf_le ⟨0, ?_⟩ (⟨V, hfd, hfr⟩ :
        {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ N + 1})
      rintro _ ⟨W, rfl⟩
      exact hsup0 W.1
    rw [Finset.sum_range_succ]
    rcases isEmpty_or_nonempty {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} with he | hne
    · have hS0 : S ≤ 0 := Real.iSup_nonpos fun x => (he.false x).elim
      refine ⟨s, hs, by omega, ?_⟩
      linarith
    · have hbdd : BddAbove (Set.range fun x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} =>
          ⟪(x : E), A x⟫_ℝ) := by
        refine ⟨‖A‖, ?_⟩
        rintro _ ⟨x, rfl⟩
        calc ⟪(x : E), A x⟫_ℝ ≤ ‖(x : E)‖ * ‖A x‖ := real_inner_le_norm _ _
          _ ≤ ‖(x : E)‖ * (‖A‖ * ‖(x : E)‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
          _ = ‖A‖ := by rw [x.2.2]; ring
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show S - δ / 2 < S by linarith)
      have hxV : (x : E) ∈ Vᗮ := x.2.1
      have hx1 : ‖(x : E)‖ = 1 := x.2.2
      have horth : ∀ w ∈ s, ⟪w, (x : E)⟫_ℝ = 0 := fun w hw =>
        (Submodule.mem_orthogonal V _).1 hxV w (Submodule.subset_span hw)
      have hxs : (x : E) ∉ s := by
        intro hmem
        have := horth _ hmem
        rw [real_inner_self_eq_norm_sq, hx1] at this
        norm_num at this
      refine ⟨insert (x : E) s, ?_, ?_, ?_⟩
      · rw [orthonormal_subtype_iff_ite] at hs ⊢
        intro v hv w hw
        rw [Finset.coe_insert] at hv hw
        rcases hv with rfl | hv <;> rcases hw with rfl | hw
        · simp [real_inner_self_eq_norm_sq, hx1]
        · have hne : (x : E) ≠ w := fun h => hxs (h ▸ hw)
          rw [if_neg hne, real_inner_comm]; exact horth w hw
        · have hne : v ≠ (x : E) := fun h => hxs (h ▸ hv)
          rw [if_neg hne]; exact horth v hv
        · exact hs v hv w hw
      · rw [Finset.card_insert_of_notMem hxs]; omega
      · rw [Finset.sum_insert hxs]
        linarith



/-- The Courant–Fischer values of a positive operator with bounded orthonormal sums are
summable. -/
lemma ev_summable [CompleteSpace E] (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) {K : ℝ}
    (hK : ∀ s : Finset E, Orthonormal ℝ (Subtype.val : ↥(s : Set E) → E) →
      ∑ v ∈ s, ⟪v, A v⟫_ℝ ≤ K) :
    Summable (fun s : ℕ => if 0 < s then eigenvalue A s else 0) := by
  have hν0 : ∀ s, 0 ≤ eigenvalue A s := fun s =>
    Real.iInf_nonneg fun V => Real.iSup_nonneg fun x => hpos _
  set f : ℕ → ℝ := fun s => if 0 < s then eigenvalue A s else 0 with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    simp only [hf]; split_ifs
    · exact hν0 s
    · exact le_rfl
  refine summable_of_sum_range_le hf0 (c := K) fun n => ?_
  have hpart : ∑ i ∈ Finset.range n, eigenvalue A (i + 1) ≤ K := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨s, hs, -, hsum⟩ := greedy A hpos n δ hδ
    have := hK s hs
    linarith
  have h1 : ∑ s ∈ Finset.range n, f s ≤ ∑ s ∈ Finset.range (n + 1), f s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ n))
      (fun i _ _ => hf0 i)
  have h2 : ∑ s ∈ Finset.range (n + 1), f s = ∑ i ∈ Finset.range n, eigenvalue A (i + 1) := by
    rw [Finset.sum_range_succ']
    simp [hf]
  linarith

/-- Ky Fan: the quadratic form summed over a finite orthonormal family is at most the trace. -/
lemma fin_le_posTrace [CompleteSpace E] (A : E →L[ℝ] E) (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    (hsum : Summable (fun s : ℕ => if 0 < s then eigenvalue A s else 0))
    {m : ℕ} (e : Fin m → E) (he : Orthonormal ℝ e) :
    ∑ j, ⟪e j, A (e j)⟫_ℝ ≤ posTrace A := by
  classical
  have hν0 : ∀ s, 0 ≤ eigenvalue A s := fun s =>
    Real.iInf_nonneg fun V => Real.iSup_nonneg fun x => hpos _
  set W : Submodule ℝ E := Submodule.span ℝ (Set.range e) with hW
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  have heW : ∀ j, e j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨N, g, μ, hg, hμ, hdiag, hpars⟩ := spectral A hA W
  have hexp : ∀ j, e j = ∑ l, ⟪g l, e j⟫_ℝ • g l := by
    intro j
    have h1 := pyth hg (e j)
    have h2 : (W.orthogonalProjectionOnto (e j) : E) = e j := by
      have := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := W) ⟨e j, heW j⟩
      rw [this]
    have h3 : ‖e j - ∑ l, ⟪g l, e j⟫_ℝ • g l‖ ^ 2 = 0 := by
      rw [h1, ← hpars, h2, sub_self]
    have h4 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    rw [norm_eq_zero, sub_eq_zero] at h4
    exact h4
  have hq : ∀ j, ⟪e j, A (e j)⟫_ℝ = ∑ l, ⟪g l, e j⟫_ℝ ^ 2 * μ l := by
    intro j
    have := quad_sum A g μ hdiag (fun l => ⟪g l, e j⟫_ℝ)
    try simp only at this
    rw [← hexp j] at this
    exact this
  have hμ0 : ∀ l, 0 ≤ μ l := fun l => by
    have := hdiag l l
    rw [if_pos rfl] at this
    rw [← this]; exact hpos _
  have hbes : ∀ l, ∑ j, ⟪g l, e j⟫_ℝ ^ 2 ≤ 1 := by
    intro l
    have hb := he.sum_inner_products_le (x := g l) (s := Finset.univ)
    have e1 : ∑ j, ⟪g l, e j⟫_ℝ ^ 2 = ∑ j, ‖⟪e j, g l⟫_ℝ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    rw [e1]
    refine hb.trans ?_
    rw [hg.1 l]; norm_num
  have hstep : ∑ j, ⟪e j, A (e j)⟫_ℝ ≤ ∑ l, μ l := by
    simp_rw [hq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.sum_mul]
    calc (∑ j, ⟪g l, e j⟫_ℝ ^ 2) * μ l ≤ 1 * μ l :=
          mul_le_mul_of_nonneg_right (hbes l) (hμ0 l)
      _ = μ l := one_mul _
  have hcf : ∑ l, μ l ≤ ∑ l : Fin N, eigenvalue A ((l : ℕ) + 1) :=
    Finset.sum_le_sum fun l _ => cf A hg hμ hdiag l
  set f : ℕ → ℝ := fun s => if 0 < s then eigenvalue A s else 0 with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    simp only [hf]; split_ifs
    · exact hν0 s
    · exact le_rfl
  have himg : ∑ l : Fin N, eigenvalue A ((l : ℕ) + 1) =
      ∑ s ∈ Finset.univ.image (fun l : Fin N => (l : ℕ) + 1), f s := by
    rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by simpa using h))]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [hf]
  have htr : ∑ s ∈ Finset.univ.image (fun l : Fin N => (l : ℕ) + 1), f s ≤ posTrace A := by
    unfold posTrace localWidthSq
    exact hsum.sum_le_tsum _ (fun i _ => hf0 i)
  linarith

end Alg

section Meas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

lemma hilbert_countable {w : Type*} (b : HilbertBasis w ℝ E) : Countable w := by
  have hdisj : Pairwise (fun i j : w =>
      Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have h1 : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j,
        b.orthonormal.2 hij]; norm_num
    nlinarith [norm_nonneg (b i - b j)]
  exact Pairwise.countable_of_isOpen_disjoint hdisj (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

variable {Ω : Type*} [MeasurableSpace Ω]

lemma lintegral_sq {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ E) (P : Measure Ω)
    {u : Ω → E} (hu : Measurable u) :
    ∫⁻ o, ENNReal.ofReal (‖u o‖ ^ 2) ∂P = ∑' i, ∫⁻ o, ENNReal.ofReal (⟪b i, u o⟫_ℝ ^ 2) ∂P := by
  rw [← lintegral_tsum]
  · congr 1; funext o
    have h := b.hasSum_inner_mul_inner (u o) (u o)
    rw [real_inner_self_eq_norm_sq] at h
    have e : (fun i => ⟪u o, b i⟫_ℝ * ⟪b i, u o⟫_ℝ) = fun i => ⟪b i, u o⟫_ℝ ^ 2 := by
      funext i; rw [real_inner_comm (b i) (u o), sq]
    rw [e] at h
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable]
  · intro i
    exact ((hu.const_inner (𝕜 := ℝ) (c := b i)).pow_const 2).ennreal_ofReal.aemeasurable

/-- If `⟪x, A x⟫ = E⟪x,u⟫⟪x,w⟫` for bounded `u, w` and `A` is positive and symmetric, then
`E⟪u, w⟫ ≤ tr A`. -/
lemma int_le_posTrace (P : Measure Ω) [IsProbabilityMeasure P] {u w : Ω → E}
    (hu : Measurable u) (hw : Measurable w) {a : ℝ} (ha : 0 ≤ a) (hua : ∀ o, ‖u o‖ ≤ a)
    (hwa : ∀ o, ‖w o‖ ≤ a) (A : E →L[ℝ] E) (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    (hq : ∀ x, ⟪x, A x⟫_ℝ = ∫ o, ⟪x, u o⟫_ℝ * ⟪x, w o⟫_ℝ ∂P) :
    ∫ o, ⟪u o, w o⟫_ℝ ∂P ≤ posTrace A := by
  classical
  have hmeas : ∀ x : E, Measurable fun o => ⟪x, u o⟫_ℝ * ⟪x, w o⟫_ℝ := fun x =>
    (hu.const_inner (𝕜 := ℝ) (c := x)).mul (hw.const_inner (𝕜 := ℝ) (c := x))
  have hint : ∀ x : E, ‖x‖ ≤ 1 → Integrable (fun o => ⟪x, u o⟫_ℝ * ⟪x, w o⟫_ℝ) P := by
    intro x hx
    refine Integrable.of_bound (hmeas x).aestronglyMeasurable (a * a)
      (Filter.Eventually.of_forall fun o => ?_)
    rw [norm_mul]
    have h1 : ‖⟪x, u o⟫_ℝ‖ ≤ a := by
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖x‖ * ‖u o‖ ≤ 1 * a := mul_le_mul hx (hua o) (norm_nonneg _) zero_le_one
        _ = a := one_mul a
    have h2 : ‖⟪x, w o⟫_ℝ‖ ≤ a := by
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖x‖ * ‖w o‖ ≤ 1 * a := mul_le_mul hx (hwa o) (norm_nonneg _) zero_le_one
        _ = a := one_mul a
    exact mul_le_mul h1 h2 (norm_nonneg _) ha
  -- bounded orthonormal sums
  have hK : ∀ s : Finset E, Orthonormal ℝ (Subtype.val : ↥(s : Set E) → E) →
      ∑ v ∈ s, ⟪v, A v⟫_ℝ ≤ a * a := by
    intro s hs
    have hv1 : ∀ v ∈ s, ‖v‖ ≤ 1 := fun v hv => by
      have := hs.1 ⟨v, hv⟩; simp only at this; rw [this]
    simp_rw [hq]
    rw [← integral_finsetSum s fun v hv => hint v (hv1 v hv)]
    have hb : ∀ o, ∑ v ∈ s, ⟪v, u o⟫_ℝ * ⟪v, w o⟫_ℝ ≤ a * a := by
      intro o
      have bes : ∀ y : E, ∑ v ∈ s, ⟪v, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
        intro y
        have hb := hs.sum_inner_products_le (x := y) (s := Finset.univ)
        have e : ∑ v ∈ s, ⟪v, y⟫_ℝ ^ 2 = ∑ i : (s : Set E), ‖⟪(i : E), y⟫_ℝ‖ ^ 2 := by
          rw [← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
        rw [e]; exact hb
      have h1 := bes (u o)
      have h2 := bes (w o)
      have h3 : ∑ v ∈ s, ⟪v, u o⟫_ℝ * ⟪v, w o⟫_ℝ ≤
          (∑ v ∈ s, ⟪v, u o⟫_ℝ ^ 2 + ∑ v ∈ s, ⟪v, w o⟫_ℝ ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_le_sum fun v _ => ?_
        nlinarith [sq_nonneg (⟪v, u o⟫_ℝ - ⟪v, w o⟫_ℝ)]
      have h4 : ‖u o‖ ^ 2 ≤ a * a := by
        rw [sq]; exact mul_le_mul (hua o) (hua o) (norm_nonneg _) ha
      have h5 : ‖w o‖ ^ 2 ≤ a * a := by
        rw [sq]; exact mul_le_mul (hwa o) (hwa o) (norm_nonneg _) ha
      linarith
    calc ∫ o, ∑ v ∈ s, ⟪v, u o⟫_ℝ * ⟪v, w o⟫_ℝ ∂P ≤ ∫ _o, a * a ∂P :=
          integral_mono (integrable_finsetSum s fun v hv => hint v (hv1 v hv))
            (integrable_const _) hb
      _ = a * a := by simp
  have hsum := ev_summable A hpos hK
  -- Hilbert basis
  obtain ⟨wι, b, -⟩ := exists_hilbertBasis ℝ E
  haveI : Countable wι := hilbert_countable b
  set c : wι → ℝ := fun i => ∫ o, ⟪b i, u o⟫_ℝ * ⟪b i, w o⟫_ℝ ∂P with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => by rw [hc]; simp only; rw [← hq]; exact hpos _
  have hcF : ∀ F : Finset wι, ∑ i ∈ F, c i ≤ posTrace A := by
    intro F
    set e : Fin F.card → E := fun j => b (F.equivFin.symm j : wι)
    have he : Orthonormal ℝ e :=
      b.orthonormal.comp _ (Subtype.val_injective.comp F.equivFin.symm.injective)
    have h1 := fin_le_posTrace A hA hpos hsum e he
    have h2 : ∑ j, ⟪e j, A (e j)⟫_ℝ = ∑ i ∈ F, c i := by
      simp_rw [hq]
      rw [← Finset.sum_coe_sort F]
      exact Equiv.sum_comp F.equivFin.symm (fun x : F => c x)
    linarith
  have htsum : ∑' i, c i ≤ posTrace A := Real.tsum_le_of_sum_le (fun i => hc0 i) hcF
  -- exchange of sum and integral
  have hpt : ∀ o, ∑' i, ⟪b i, u o⟫_ℝ * ⟪b i, w o⟫_ℝ = ⟪u o, w o⟫_ℝ := by
    intro o
    have h := b.hasSum_inner_mul_inner (u o) (w o)
    have e : (fun i => ⟪u o, b i⟫_ℝ * ⟪b i, w o⟫_ℝ) = fun i => ⟪b i, u o⟫_ℝ * ⟪b i, w o⟫_ℝ := by
      funext i; rw [real_inner_comm (b i) (u o)]
    rw [e] at h
    exact h.tsum_eq
  have hfin : ∑' i, ∫⁻ o, ‖⟪b i, u o⟫_ℝ * ⟪b i, w o⟫_ℝ‖ₑ ∂P ≠ ⊤ := by
    have hle : ∀ i, ∫⁻ o, ‖⟪b i, u o⟫_ℝ * ⟪b i, w o⟫_ℝ‖ₑ ∂P ≤
        ∫⁻ o, ENNReal.ofReal (⟪b i, u o⟫_ℝ ^ 2) ∂P +
          ∫⁻ o, ENNReal.ofReal (⟪b i, w o⟫_ℝ ^ 2) ∂P := by
      intro i
      rw [← lintegral_add_left
        ((hu.const_inner (𝕜 := ℝ) (c := b i)).pow_const 2).ennreal_ofReal]
      refine lintegral_mono fun o => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul]
      nlinarith [sq_abs ⟪b i, u o⟫_ℝ, sq_abs ⟪b i, w o⟫_ℝ, abs_nonneg ⟪b i, u o⟫_ℝ,
        abs_nonneg ⟪b i, w o⟫_ℝ, sq_nonneg (|⟪b i, u o⟫_ℝ| - |⟪b i, w o⟫_ℝ|)]
    have hbd : ∀ {v : Ω → E}, Measurable v → (∀ o, ‖v o‖ ≤ a) →
        ∑' i, ∫⁻ o, ENNReal.ofReal (⟪b i, v o⟫_ℝ ^ 2) ∂P ≠ ⊤ := by
      intro v hv hva
      rw [← lintegral_sq b P hv]
      refine ne_top_of_le_ne_top (b := ∫⁻ _o, ENNReal.ofReal (a ^ 2) ∂P) ?_ ?_
      · simp
      · refine lintegral_mono fun o => ENNReal.ofReal_le_ofReal ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hva o) 2
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.2 ⟨hbd hu hua, hbd hw hwa⟩
  have hex := integral_tsum (μ := P) (fun i => (hmeas (b i)).aestronglyMeasurable) hfin
  simp_rw [hpt] at hex
  rw [hex]
  exact htsum

end Meas

end UniformKIV.DE

namespace UniformKIV.DE

lemma lfun_pos' {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : 0 < lfun η := by
  unfold lfun
  apply Real.log_pos
  rw [lt_div_iff₀ hη0]; linarith

/-- The Bernstein threshold of Theorem 6.14 with `τ = log(1/η)` is at most
`2 l(η) σ/√n + l(η) B/n`. -/
lemma thr_le {σ B : ℝ} (hσ : 0 ≤ σ) (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) :
    Real.sqrt (2 * σ ^ 2 * Real.log (1 / η) / n) + Real.sqrt (σ ^ 2 / n) +
        2 * B * Real.log (1 / η) / (3 * n) ≤
      2 * lfun η * σ / Real.sqrt n + lfun η * B / n := by
  set τ := Real.log (1 / η) with hτ
  have hτ0 : 0 < τ := Real.log_pos (by rw [lt_div_iff₀ hη0]; linarith)
  have hl : lfun η = Real.log 2 + τ := by
    unfold lfun; rw [hτ, div_eq_mul_one_div 2 η, Real.log_mul (by norm_num)]
    have : (1 / η) ≠ 0 := by positivity
    exact this
  have hlog2 := Real.log_two_gt_d9
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hN
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hN.le
  have h1 : Real.sqrt (2 * σ ^ 2 * τ / n) ≤ σ / Real.sqrt n * (2 * τ + 1 / 4) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, div_pow, hs2]
    have : 2 * τ ≤ (2 * τ + 1 / 4) ^ 2 := by nlinarith [sq_nonneg (2 * τ - 1 / 4)]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg σ)
    linarith
  have h2 : Real.sqrt (σ ^ 2 / n) ≤ σ / Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, hs2]
  have h3 : 2 * B * τ / (3 * n) ≤ lfun η * B / n := by
    rw [div_le_div_iff₀ (by positivity) hN]
    rw [hl]
    nlinarith [mul_nonneg hB hN.le, mul_nonneg (mul_nonneg hB hN.le) hτ0.le]
  have h4 : σ / Real.sqrt n * (2 * τ + 1 / 4) + σ / Real.sqrt n ≤ 2 * lfun η * σ / Real.sqrt n := by
    have hσs : 0 ≤ σ / Real.sqrt n := by positivity
    have e : 2 * lfun η * σ / Real.sqrt n = σ / Real.sqrt n * (2 * lfun η) := by ring
    rw [e, ← mul_add_one]
    refine mul_le_mul_of_nonneg_left ?_ hσs
    rw [hl]; linarith
  linarith

section Bern

variable {Ω : Type*} [MeasurableSpace Ω] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- Bernstein's inequality (Theorem 6.14) for an i.i.d. sample in product form. -/
lemma iid_bern (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → H) (hZ : Measurable Z)
    (hmean : ∫ o, Z o ∂P = 0) {B σ : ℝ} (hB : 0 < B) (hσ : 0 < σ)
    (hb : ∀ᵐ o ∂P, ‖Z o‖ ≤ B) (hv : ∫ o, ‖Z o‖ ^ 2 ∂P ≤ σ ^ 2) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (Measure.pi (fun _ : Fin n => P)).real {D | 2 * lfun η * σ / Real.sqrt n + lfun η * B / n <
      ‖(n : ℝ)⁻¹ • ∑ i, Z (D i)‖} ≤ η := by
  have hn0 : 0 < n := hn
  have hτ0 : 0 < Real.log (1 / η) := Real.log_pos (by rw [lt_div_iff₀ hη0]; linarith)
  have h := SupportVectorMachines.Concentration.theorem_6_14_bernstein_hilbert_space
    (Measure.pi (fun _ : Fin n => P)) B σ hB hσ n hn0 (fun i D => Z (D i))
    (fun i => hZ.comp (measurable_pi_apply i))
    (iIndepFun_pi (X := fun _ => Z) (fun _ => hZ.aemeasurable)) ?_ ?_ ?_ (Real.log (1 / η)) hτ0
  · have hexp : Real.exp (-Real.log (1 / η)) = η := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; simp
    rw [hexp] at h
    refine le_trans (measureReal_mono ?_) h
    intro D hD
    simp only [Set.mem_setOf_eq] at hD ⊢
    have e : (1 / (n : ℝ)) • ∑ i, Z (D i) = (n : ℝ)⁻¹ • ∑ i, Z (D i) := by rw [one_div]
    rw [e]
    exact le_trans (thr_le hσ.le hB.le hn hη0 hη1) hD.le
  · intro i
    have he := measurePreserving_eval (fun _ : Fin n => P) i
    show ∫ D, Z (D i) ∂(Measure.pi fun _ : Fin n => P) = 0
    have h1 : ∫ y, Z y ∂(Measure.map (Function.eval i) (Measure.pi fun _ : Fin n => P)) =
        ∫ D, Z (D i) ∂(Measure.pi fun _ : Fin n => P) :=
      integral_map he.measurable.aemeasurable (by rw [he.map_eq]; exact hZ.aestronglyMeasurable)
    rw [he.map_eq] at h1
    rw [← h1]; exact hmean
  · intro i
    exact (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hb
  · intro i
    have he := measurePreserving_eval (fun _ : Fin n => P) i
    refine le_trans (le_of_eq ?_) hv
    show ∫ D, ‖Z (D i)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => P) = _
    have h1 : ∫ y, ‖Z y‖ ^ 2 ∂(Measure.map (Function.eval i) (Measure.pi fun _ : Fin n => P)) =
        ∫ D, ‖Z (D i)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => P) :=
      integral_map (f := fun y => ‖Z y‖ ^ 2) he.measurable.aemeasurable (by
        rw [he.map_eq]
        exact (continuous_norm.pow 2).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    rw [he.map_eq] at h1
    rw [← h1]

end Bern

end UniformKIV.DE

namespace UniformKIV.DE

open UniformSpace TopologicalSpace ContinuousLinearMap
open scoped TensorProduct

section OuterB

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [SeparableSpace F] [MeasurableSpace F] [BorelSpace F]
  {Ω : Type*} [MeasurableSpace Ω]

lemma outer_int (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → E} {g : Ω → F}
    (hf : Measurable f) (hg : Measurable g) {a b : ℝ} (hfa : ∀ o, ‖f o‖ ≤ a)
    (hgb : ∀ o, ‖g o‖ ≤ b) :
    Integrable (fun o => outer (g o) (f o)) P := by
  have hc : Continuous (fun p : E × F => outer p.2 p.1) :=
    ((smulRightL ℝ E F).continuous.comp ((innerSL ℝ).continuous.comp continuous_fst)).clm_apply
      continuous_snd
  refine Integrable.of_bound
    (hc.comp_stronglyMeasurable (hf.stronglyMeasurable.prodMk hg.stronglyMeasurable)).aestronglyMeasurable
    (a * b) (Filter.Eventually.of_forall fun o => ?_)
  rw [outer, norm_smulRight_apply]
  have hnorm : ‖innerSL ℝ (f o)‖ ≤ a := calc
    _ ≤ ‖innerSL ℝ (E := E)‖ * ‖f o‖ := (innerSL ℝ).le_opNorm _
    _ ≤ 1 * ‖f o‖ := mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg _)
    _ ≤ a := by simpa using hfa o
  exact mul_le_mul hnorm (hgb o) (norm_nonneg _) ((norm_nonneg _).trans (hfa o))

lemma outer_int_apply (P : Measure Ω) {f : Ω → E} {g : Ω → F}
    (hi : Integrable (fun o => outer (g o) (f o)) P) (x : E) (y : F) :
    ⟪y, (∫ o, outer (g o) (f o) ∂P) x⟫_ℝ = ∫ o, ⟪x, f o⟫_ℝ * ⟪y, g o⟫_ℝ ∂P := by
  rw [ContinuousLinearMap.integral_apply hi, ← integral_inner (hi.apply_continuousLinearMap x)]
  apply integral_congr_ae
  filter_upwards with o
  change ⟪y, ⟪f o, x⟫_ℝ • g o⟫_ℝ = _
  rw [real_inner_smul_right, real_inner_comm (f o)]

/-- Bernstein's inequality for the empirical cross-covariance, through the Hilbert–Schmidt
embedding `x ⊗ y`. -/
lemma outer_bern (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → E} {g : Ω → F}
    (hf : Measurable f) (hg : Measurable g) {a b : ℝ} (ha0 : 0 ≤ a) (hfa : ∀ o, ‖f o‖ ≤ a)
    (hgb : ∀ o, ‖g o‖ ≤ b) (hab : 0 < a * b) {σ : ℝ} (hσ : 0 < σ)
    (hv : ∫ o, ‖f o‖ ^ 2 * ‖g o‖ ^ 2 ∂P ≤ σ ^ 2) {n : ℕ} (hn : 1 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    (Measure.pi (fun _ : Fin n => P)).real {D |
      2 * lfun η * σ / Real.sqrt n + lfun η * (2 * (a * b)) / n <
        ‖(n : ℝ)⁻¹ • ∑ i, outer (g (D i)) (f (D i)) - ∫ o, outer (g o) (f o) ∂P‖} ≤ η := by
  let t : E × F → E ⊗[ℝ] F := fun p => p.1 ⊗ₜ[ℝ] p.2
  have ht : Continuous t := TensorProduct.continuous_tmul
  let _ : SeparableSpace (E ⊗[ℝ] F) := by
    have hs := (isSeparable_range ht).span (R := ℝ)
    have he : Set.range t = {q | ∃ u v, u ⊗ₜ[ℝ] v = q} := by
      ext q
      exact ⟨fun ⟨⟨u, v⟩, h⟩ => ⟨u, v, h⟩, fun ⟨u, v, h⟩ => ⟨(u, v), h⟩⟩
    rw [he, TensorProduct.span_tmul_eq_top] at hs
    exact isSeparable_univ_iff.mp hs
  let H := Completion (E ⊗[ℝ] F)
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let T : Ω → H := fun o => (↑(f o ⊗ₜ[ℝ] g o) : H)
  have hm : Measurable T :=
    ((Completion.continuous_coe _).comp ht).measurable.comp (hf.prodMk hg)
  have hTn : ∀ o, ‖T o‖ = ‖f o‖ * ‖g o‖ := fun o => by
    change ‖(↑(f o ⊗ₜ[ℝ] g o) : H)‖ = _
    rw [Completion.norm_coe, TensorProduct.norm_tmul]
  have hTb : ∀ o, ‖T o‖ ≤ a * b := fun o => by
    rw [hTn]; exact mul_le_mul (hfa o) (hgb o) (norm_nonneg _) ha0
  have hit : Integrable T P :=
    Integrable.of_bound hm.aestronglyMeasurable (a * b) (Filter.Eventually.of_forall hTb)
  set m := ∫ o, T o ∂P with hmdef
  have hmb : ‖m‖ ≤ a * b := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono hit.norm (integrable_const (a * b)) hTb
  set Z : Ω → H := fun o => T o - m with hZ
  have hZm : Measurable Z := hm.sub measurable_const
  have hZ0 : ∫ o, Z o ∂P = 0 := by
    rw [hZ, integral_sub hit (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hZb : ∀ o, ‖Z o‖ ≤ 2 * (a * b) := fun o => by
    refine (norm_sub_le _ _).trans ?_
    linarith [hTb o]
  have hsq : ∀ o, ‖Z o‖ ^ 2 = ‖T o‖ ^ 2 - 2 * ⟪m, T o⟫_ℝ + ‖m‖ ^ 2 := fun o => by
    rw [hZ, norm_sub_sq_real, real_inner_comm]
  have hiT2 : Integrable (fun o => ‖T o‖ ^ 2) P :=
    Integrable.of_bound ((continuous_norm.pow 2).comp_aestronglyMeasurable hm.aestronglyMeasurable)
      ((a * b) ^ 2) (Filter.Eventually.of_forall fun o => by
        rw [Real.norm_eq_abs, abs_pow, abs_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hTb o) 2)
  have hiTm : Integrable (fun o => ⟪m, T o⟫_ℝ) P := hit.const_inner m
  have hvar : ∫ o, ‖Z o‖ ^ 2 ∂P ≤ σ ^ 2 := by
    simp_rw [hsq]
    rw [integral_add (f := fun o => ‖T o‖ ^ 2 - 2 * ⟪m, T o⟫_ℝ) (g := fun _ => ‖m‖ ^ 2)
      (by exact hiT2.sub (hiTm.const_mul 2)) (integrable_const _),
      integral_sub (f := fun o => ‖T o‖ ^ 2) (g := fun o => 2 * ⟪m, T o⟫_ℝ) hiT2
        (by exact hiTm.const_mul 2), integral_const_mul, integral_inner hit m,
      integral_const, probReal_univ, one_smul, real_inner_self_eq_norm_sq]
    have h1 : ∫ o, ‖T o‖ ^ 2 ∂P ≤ σ ^ 2 := by
      refine le_trans (le_of_eq ?_) hv
      congr 1; funext o; rw [hTn, mul_pow]
    have h2 := sq_nonneg ‖m‖
    have e : ∫ o, ‖T o‖ ^ 2 ∂P - 2 * ‖m‖ ^ 2 + ‖m‖ ^ 2 = ∫ o, ‖T o‖ ^ 2 ∂P - ‖m‖ ^ 2 := by ring
    rw [e]
    linarith
  have hbern := iid_bern P Z hZm hZ0 (B := 2 * (a * b)) (by positivity) hσ
    (Filter.Eventually.of_forall hZb) hvar hn hη0 hη1
  refine le_trans (measureReal_mono ?_) hbern
  intro D hD
  simp only [Set.mem_setOf_eq] at hD ⊢
  refine lt_of_lt_of_le hD ?_
  -- operator norm ≤ Hilbert–Schmidt norm
  have hi := outer_int P hf hg hfa hgb
  set Bop := (n : ℝ)⁻¹ • ∑ i, outer (g (D i)) (f (D i)) - ∫ o, outer (g o) (f o) ∂P
  set V := (n : ℝ)⁻¹ • ∑ i, Z (D i)
  have hV : V = (n : ℝ)⁻¹ • ∑ i, T (D i) - m := by
    have hN : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      linarith
    simp only [V, hZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN,
      one_smul]
  have he (x : E) (y : F) : ⟪y, Bop x⟫_ℝ = ⟪(↑(x ⊗ₜ[ℝ] y) : H), V⟫_ℝ := by
    rw [hV]
    simp only [Bop]
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, inner_sub_right, real_inner_smul_right, inner_sum,
      outer_int_apply P hi, inner_sub_right, real_inner_smul_right, inner_sum, hmdef,
      ← integral_inner hit]
    simp only [T, Completion.inner_coe, TensorProduct.inner_tmul, outer, smulRight_apply,
      innerSL_apply_apply, real_inner_smul_right, real_inner_comm x]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
    show _ = ⟪(↑(x ⊗ₜ[ℝ] y) : H), (↑(f o ⊗ₜ[ℝ] g o) : H)⟫_ℝ
    rw [Completion.inner_coe, TensorProduct.inner_tmul]
  have hle : ‖Bop‖ ≤ ‖V‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    by_cases h : Bop x = 0
    · rw [h, norm_zero]; positivity
    have hs := (he x (Bop x)).trans_le (real_inner_le_norm _ _)
    rw [real_inner_self_eq_norm_sq, Completion.norm_coe, TensorProduct.norm_tmul] at hs
    apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr h)).mp
    nlinarith only [hs]
  exact hle

end OuterB

end UniformKIV.DE

namespace UniformKIV.DE

open TopologicalSpace

section Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bounded operator that is symmetric and positive definite. -/
def PosDefOp (Q : E →L[ℝ] E) : Prop :=
  (∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) ∧ ∀ x, x ≠ 0 → 0 < ⟪x, Q x⟫_ℝ

/-- `E` with the weighted inner product `⟪x, Q y⟫`. -/
def WSp (Q : E →L[ℝ] E) : Type _ := E

instance (Q : E →L[ℝ] E) : AddCommGroup (WSp Q) := inferInstanceAs (AddCommGroup E)
instance (Q : E →L[ℝ] E) : Module ℝ (WSp Q) := inferInstanceAs (Module ℝ E)

/-- The identity map `E → WSp Q`. -/
def toW (Q : E →L[ℝ] E) : E ≃ₗ[ℝ] WSp Q := LinearEquiv.refl ℝ E

lemma pos_semi {Q : E →L[ℝ] E} (hQ : PosDefOp Q) (x : E) : 0 ≤ ⟪x, Q x⟫_ℝ := by
  by_cases h : x = 0
  · simp [h]
  · exact (hQ.2 x h).le

/-- The weighted inner product structure. -/
@[instance_reducible] noncomputable def wcore (Q : E →L[ℝ] E) [hQ : Fact (PosDefOp Q)] :
    InnerProductSpace.Core ℝ (WSp Q) where
  inner x y := ⟪(toW Q).symm x, Q ((toW Q).symm y)⟫_ℝ
  conj_inner_symm x y := by
    simp only [RCLike.conj_to_real]
    rw [← hQ.out.1, real_inner_comm]
  re_inner_nonneg x := by
    simpa using pos_semi hQ.out ((toW Q).symm x)
  add_left x y z := by
    simp only [map_add, inner_add_left]
  smul_left x y r := by
    simp only [map_smul, real_inner_smul_left, RCLike.conj_to_real]
  definite x h := by
    by_contra hx
    have hx' : (toW Q).symm x ≠ 0 := by simpa using hx
    exact (hQ.out.2 _ hx').ne' h

noncomputable instance (Q : E →L[ℝ] E) [Fact (PosDefOp Q)] : NormedAddCommGroup (WSp Q) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WSp Q) _ _ _ (wcore Q)

noncomputable instance (Q : E →L[ℝ] E) [Fact (PosDefOp Q)] : InnerProductSpace ℝ (WSp Q) :=
  InnerProductSpace.ofCore (wcore Q).toCore

variable (Q : E →L[ℝ] E) [hQ : Fact (PosDefOp Q)]

lemma inner_toW (x y : E) : ⟪toW Q x, toW Q y⟫_ℝ = ⟪x, Q y⟫_ℝ := rfl

lemma norm_toW_sq (x : E) : ‖toW Q x‖ ^ 2 = ⟪x, Q x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_toW]

lemma norm_toW (x : E) : ‖toW Q x‖ = Real.sqrt ⟪x, Q x⟫_ℝ := by
  rw [← norm_toW_sq, Real.sqrt_sq (norm_nonneg _)]

lemma continuous_toW : Continuous (toW Q) := by
  have hb : ∀ x, ‖(toW Q).toLinearMap x‖ ≤ Real.sqrt ‖Q‖ * ‖x‖ := by
    intro x
    change ‖toW Q x‖ ≤ _
    rw [norm_toW]
    have h1 : ⟪x, Q x⟫_ℝ ≤ (Real.sqrt ‖Q‖ * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      calc ⟪x, Q x⟫_ℝ ≤ ‖x‖ * ‖Q x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖Q‖ * ‖x‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm x) (norm_nonneg _)
        _ = ‖Q‖ * ‖x‖ ^ 2 := by ring
    calc Real.sqrt ⟪x, Q x⟫_ℝ ≤ Real.sqrt ((Real.sqrt ‖Q‖ * ‖x‖) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt ‖Q‖ * ‖x‖ := Real.sqrt_sq (by positivity)
  exact AddMonoidHomClass.continuous_of_bound (toW Q).toLinearMap _ hb

instance [SeparableSpace E] : SeparableSpace (WSp Q) :=
  DenseRange.separableSpace (toW Q).surjective.denseRange (continuous_toW Q)

end Weighted

end UniformKIV.DE

namespace UniformKIV.DE

open UniformKIV.F1L TopologicalSpace

section ModelFacts

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar) {μ : ℝ} (hμ : 0 < μ)

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma Rz_eq : Rz M μ = Rg (Sz M) μ := rfl

include hM hμ

lemma Rz_comm (x : Hz) : Rz M μ (Sz M x) = Sz M (Rz M μ x) := by
  rw [Rz_eq]
  refine Rg_of_eq (Sz_posSym M hM) hμ ?_
  have h := Rg_cancel (Sz_posSym M hM) hμ x
  rw [← map_smul, ← map_add, h]

lemma Rz_sym (a b : Hz) : ⟪Rz M μ a, b⟫_ℝ = ⟪a, Rz M μ b⟫_ℝ :=
  Rg_sym (Sz_posSym M hM) hμ a b

lemma Rz_posDef : PosDefOp (Rz M μ) := by
  refine ⟨Rz_sym M hM hμ, fun x hx => ?_⟩
  have hc := Rg_cancel (Sz_posSym M hM) hμ x
  rw [← Rz_eq] at hc
  have hne : Rz M μ x ≠ 0 := by
    intro h0
    apply hx
    rw [← hc, h0]; simp
  have h1 := Rg_norm_sq (Sz_posSym M hM) hμ x
  rw [← Rz_eq] at h1
  have h2 : 0 < ‖Rz M μ x‖ := norm_pos_iff.2 hne
  rw [real_inner_comm]
  nlinarith [mul_pos hμ (pow_pos h2 2)]

lemma phi_meas : Measurable (fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1) := hM.2.2.1.comp measurable_fst

lemma psi_meas : Measurable (fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1) :=
  hM.2.1.comp (measurable_fst.comp measurable_snd)

lemma Rphi_meas : Measurable (fun o : 𝒵 × 𝒳 × ℝ => Rz M μ (M.ϕ o.1)) :=
  (Rz M μ).continuous.measurable.comp (phi_meas M hM hμ)

lemma Rz_norm_le (y : Hz) : ‖Rz M μ y‖ ≤ ‖y‖ / μ := Rg_norm (Sz_posSym M hM) hμ y

lemma Rz_quad_le (y : Hz) : ⟪y, Rz M μ y⟫_ℝ ≤ ‖y‖ ^ 2 / μ := by
  rw [← Rz_sym M hM hμ]; exact Rg_quad (Sz_posSym M hM) hμ y

lemma Rz_quad_nonneg (y : Hz) : 0 ≤ ⟪y, Rz M μ y⟫_ℝ := by
  rw [← Rz_sym M hM hμ]; exact Rg_pos (Sz_posSym M hM) hμ y

lemma Rphi_bdd (z : 𝒵) : ‖Rz M μ (M.ϕ z)‖ ≤ κz / μ :=
  (Rz_norm_le M hM hμ _).trans (div_le_div_of_nonneg_right (hM.2.2.2.2.2.2.2.1 z) hμ.le)

/-- `E‖(S_z+µ)^{-1}ϕ(Z)‖² ≤ n_z(µ)`. -/
lemma nz_bound : ∫ o, ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P ≤ nz M μ := by
  have _ := hM.1
  have hκ : 0 ≤ κz / μ := div_nonneg hM.2.2.2.2.1.le hμ.le
  have key := int_le_posTrace M.P (Rphi_meas M hM hμ) (Rphi_meas M hM hμ) hκ
    (fun o => Rphi_bdd M hM hμ o.1) (fun o => Rphi_bdd M hM hμ o.1)
    (Rz M μ ∘L Rz M μ ∘L Sz M) ?_ ?_ ?_
  · simpa only [real_inner_self_eq_norm_sq, nz] using key
  · intro x y
    simp only [ContinuousLinearMap.comp_apply]
    rw [Rz_sym M hM hμ, Rz_sym M hM hμ, (Sz_posSym M hM).2, Rz_comm M hM hμ, Rz_comm M hM hμ]
  · intro x
    simp only [ContinuousLinearMap.comp_apply]
    rw [← Rz_sym M hM hμ, Rz_comm M hM hμ, real_inner_comm]
    exact (Sz_posSym M hM).1 _
  · intro x
    simp only [ContinuousLinearMap.comp_apply]
    rw [← Rz_sym M hM hμ, Rz_comm M hM hμ, inner_Sz M hM]
    congr 1; funext o
    rw [real_inner_comm (Rz M μ x) (M.ϕ o.1), Rz_sym M hM hμ x (M.ϕ o.1)]

/-- `E⟪ϕ(Z),(S_z+µ)^{-1}ϕ(Z)⟫ ≤ tr((S_z+µ)^{-1}S_z)`. -/
lemma trz1_bound : ∫ o, ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ ∂M.P ≤ trz1 M μ := by
  have _ := hM.1
  have hκ0 := hM.2.2.2.2.1
  set a := max κz (κz / μ)
  have ha : 0 ≤ a := le_max_of_le_left hκ0.le
  refine int_le_posTrace M.P (phi_meas M hM hμ) (Rphi_meas M hM hμ) ha
    (fun o => (hM.2.2.2.2.2.2.2.1 o.1).trans (le_max_left _ _))
    (fun o => (Rphi_bdd M hM hμ o.1).trans (le_max_right _ _))
    (Rz M μ ∘L Sz M) ?_ ?_ ?_
  · intro x y
    simp only [ContinuousLinearMap.comp_apply]
    rw [Rz_sym M hM hμ, (Sz_posSym M hM).2, Rz_comm M hM hμ]
  · intro x
    simp only [ContinuousLinearMap.comp_apply]
    have hc := Rg_cancel (Sz_posSym M hM) hμ x
    rw [← Rz_eq] at hc
    rw [Rz_comm M hM hμ]
    have e : ⟪Sz M (Rz M μ x) + μ • Rz M μ x, Sz M (Rz M μ x)⟫_ℝ =
        ⟪Sz M (Rz M μ x), Sz M (Rz M μ x)⟫_ℝ + μ * ⟪Rz M μ x, Sz M (Rz M μ x)⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left]
    rw [hc] at e
    rw [e]
    have h1 : 0 ≤ ⟪Sz M (Rz M μ x), Sz M (Rz M μ x)⟫_ℝ := real_inner_self_nonneg
    have h2 := (Sz_posSym M hM).1 (Rz M μ x)
    rw [real_inner_comm] at h2
    nlinarith [mul_nonneg hμ.le h2]
  · intro x
    simp only [ContinuousLinearMap.comp_apply]
    rw [← Rz_sym M hM hμ, inner_Sz M hM]
    congr 1; funext o
    rw [Rz_sym M hM hμ x (M.ϕ o.1), real_inner_comm x (M.ϕ o.1), mul_comm]

end ModelFacts

end UniformKIV.DE

namespace UniformKIV.DE

section Scalar

variable {Ω : Type*} [MeasurableSpace Ω]

lemma intg_bdd (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ o, |f o| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun o => by rw [Real.norm_eq_abs]; exact h o)

lemma sqrt_le_n {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc Real.sqrt n ≤ Real.sqrt n * Real.sqrt n :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 h1)
    _ = n := Real.mul_self_sqrt (by positivity)

lemma n_eq_sq {n : ℕ} : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
  (Real.mul_self_sqrt (by positivity)).symm

/-- Bernstein for a bounded nonnegative scalar: with probability at least `1 - η`,
`E_n ξ ≤ E ξ + 2 l σ/√n + l b/n` whenever `b E ξ ≤ σ²`. -/
lemma scalar_bern (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ) (hξ : Measurable ξ)
    {b : ℝ} (hb : 0 < b) (h0 : ∀ o, 0 ≤ ξ o) (h1 : ∀ᵐ o ∂P, ξ o ≤ b) {σ : ℝ} (hσ : 0 < σ)
    (hv : b * ∫ o, ξ o ∂P ≤ σ ^ 2) {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (Measure.pi (fun _ : Fin n => P)).real {D | (∫ o, ξ o ∂P) +
      (2 * lfun η * σ / Real.sqrt n + lfun η * b / n) < (n : ℝ)⁻¹ * ∑ i, ξ (D i)} ≤ η := by
  set c := ∫ o, ξ o ∂P with hc
  have hi : Integrable ξ P := Integrable.of_bound hξ.aestronglyMeasurable b (by
    filter_upwards [h1] with o ho
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 o)]; exact ho)
  have hc0 : 0 ≤ c := integral_nonneg h0
  have hcb : c ≤ b := by
    have := integral_mono_ae hi (integrable_const b) h1
    simpa using this
  let Z : Ω → ℝ := fun o => ξ o - c
  have hZ : Measurable Z := hξ.sub measurable_const
  have hmean : ∫ o, Z o ∂P = 0 := by
    simp only [Z]
    rw [integral_sub hi (integrable_const c)]
    simp [← hc]
  have hbd : ∀ᵐ o ∂P, ‖Z o‖ ≤ b := by
    filter_upwards [h1] with o ho
    simp only [Z, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith [h0 o]
  have hvar : ∫ o, ‖Z o‖ ^ 2 ∂P ≤ σ ^ 2 := by
    have hg : Integrable (fun o => (b - 2 * c) * ξ o + c ^ 2) P :=
      (hi.const_mul _).add (integrable_const _)
    have hle : ∫ o, ‖Z o‖ ^ 2 ∂P ≤ ∫ o, ((b - 2 * c) * ξ o + c ^ 2) ∂P := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun o => by positivity) hg ?_
      filter_upwards [h1] with o ho
      simp only [Z, Real.norm_eq_abs, sq_abs]
      nlinarith [h0 o]
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul] at hle
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    rw [← hc] at hle
    nlinarith
  have h := iid_bern P Z hZ hmean hb hσ hbd hvar hn hη0 hη1
  refine le_trans (measureReal_mono (fun D hD => ?_)) h
  simp only [Set.mem_setOf_eq] at hD ⊢
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e : (n : ℝ)⁻¹ • ∑ i, Z (D i) = (n : ℝ)⁻¹ * ∑ i, ξ (D i) - c := by
    simp only [Z, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e, Real.norm_eq_abs]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end Scalar

end UniformKIV.DE

namespace UniformKIV.DE

open UniformKIV.F1L TopologicalSpace

section Scalar2

variable {Ω : Type*} [MeasurableSpace Ω]

lemma int_le_c (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ}
    (h : ∀ᵐ o ∂P, |f o| ≤ C) : ∫ o, f o ∂P ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := C)
    (by filter_upwards [h] with o ho; rw [Real.norm_eq_abs]; exact ho)
  simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

lemma ur {μ : Measure Ω} [IsFiniteMeasure μ] {s t : Set Ω} {a b : ℝ} (hs : μ.real s ≤ a)
    (ht : μ.real t ≤ b) : μ.real (s ∪ t) ≤ a + b :=
  (measureReal_union_le s t).trans (add_le_add hs ht)

lemma sq_le_of {x a : ℝ} (hx : 0 ≤ x) (h : x ≤ a) : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx h 2

/-- Scalar Bernstein event, version with `σ = b`. -/
lemma scal_v1 (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ) (hξ : Measurable ξ)
    {b m T : ℝ} (hb : 0 < b) (h0 : ∀ o, 0 ≤ ξ o) (h1 : ∀ᵐ o ∂P, ξ o ≤ b)
    (hm : ∫ o, ξ o ∂P ≤ m) {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hT : m + 2 * lfun η * (2 * b / n + Real.sqrt (b ^ 2 / n)) ≤ T) :
    (Measure.pi (fun _ : Fin n => P)).real {D | ¬ (n : ℝ)⁻¹ * ∑ i, ξ (D i) ≤ T} ≤ η := by
  have hib : ∫ o, ξ o ∂P ≤ b :=
    int_le_c P (by filter_upwards [h1] with o ho; rw [abs_of_nonneg (h0 o)]; exact ho)
  have h := scalar_bern P ξ hξ hb h0 h1 (σ := b) hb (by nlinarith) hn hη0 hη1
  refine le_trans (measureReal_mono (fun D hD => ?_)) h
  simp only [Set.mem_setOf_eq, not_le] at hD ⊢
  refine lt_of_le_of_lt ?_ hD
  have hL := lfun_pos' hη0 hη1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt n with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hns : (n : ℝ) = s * s := n_eq_sq
  rw [Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ n), Real.sqrt_sq hb.le, ← hs_def] at hT
  try rw [← hs_def]
  rw [hns] at hT ⊢
  have key : 2 * lfun η * (2 * b / (s * s) + b / s) - (2 * lfun η * b / s + lfun η * b / (s * s))
      = 3 * lfun η * b / (s * s) := by field_simp; ring
  have : 0 ≤ 3 * lfun η * b / (s * s) := by positivity
  linarith

/-- Scalar Bernstein event, version with `σ = √(b m) + b/√n`. -/
lemma scal_v2 (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ) (hξ : Measurable ξ)
    {b m T : ℝ} (hb : 0 < b) (h0 : ∀ o, 0 ≤ ξ o) (h1 : ∀ᵐ o ∂P, ξ o ≤ b)
    (hm : ∫ o, ξ o ∂P ≤ m) {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hT : m + 2 * lfun η * (2 * b / n + Real.sqrt (b * m / n)) ≤ T) :
    (Measure.pi (fun _ : Fin n => P)).real {D | ¬ (n : ℝ)⁻¹ * ∑ i, ξ (D i) ≤ T} ≤ η := by
  have hL := lfun_pos' hη0 hη1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : 0 ≤ m := (integral_nonneg h0).trans hm
  set s := Real.sqrt n with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hns : (n : ℝ) = s * s := n_eq_sq
  set r := Real.sqrt (b * m) with hr_def
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = b * m := Real.sq_sqrt (by positivity)
  have hσ : 0 < r + b / s := by positivity
  have hv : b * ∫ o, ξ o ∂P ≤ (r + b / s) ^ 2 := by
    have : b * ∫ o, ξ o ∂P ≤ b * m := mul_le_mul_of_nonneg_left hm hb.le
    nlinarith [div_nonneg hb.le hs.le]
  have h := scalar_bern P ξ hξ hb h0 h1 hσ hv hn hη0 hη1
  refine le_trans (measureReal_mono (fun D hD => ?_)) h
  simp only [Set.mem_setOf_eq, not_le] at hD ⊢
  refine lt_of_le_of_lt ?_ hD
  rw [Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ n), ← hs_def, ← hr_def] at hT
  try rw [← hs_def]
  rw [hns] at hT ⊢
  have key : 2 * lfun η * (2 * b / (s * s) + r / s) -
      (2 * lfun η * (r + b / s) / s + lfun η * b / (s * s)) = lfun η * b / (s * s) := by
    field_simp; ring
  have : 0 ≤ lfun η * b / (s * s) := by positivity
  linarith

end Scalar2

end UniformKIV.DE
lemma resid_mean {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    {M : KIVModel 𝒵 𝒳 Hx Hz} {a b c : ℝ} (hs : Standing M a b c) :
    (∫ o, resid M o • M.ϕ o.1 ∂M.P) = 0 := by
  obtain ⟨hp,hx,hz,_,_,_,_,bz,_,_,hb,he⟩ := hs
  let X := fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1
  let Z := fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1
  have mx : Measurable X := hx.comp measurable_snd.fst
  have mz : Measurable Z := hz.comp measurable_fst
  have hm : Measurable (resid M) := measurable_snd.snd.sub (measurable_const.inner mx)
  have hr := Integrable.of_bound (μ := M.P) hm.aestronglyMeasurable c (by simpa [Real.norm_eq_abs] using hb)
  have hi : Integrable (fun o => resid M o • Z o) M.P := by
    refine Integrable.of_bound (hm.smul mz).aestronglyMeasurable (c*b) ?_
    filter_upwards [hb] with o ho
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ho (bz _) (norm_nonneg _) ((abs_nonneg _).trans ho)
  apply ext_inner_left ℝ
  intro y
  have hh : Integrable ((fun o => ⟪y, Z o⟫_ℝ) * resid M) M.P := by
    refine hr.bdd_mul (measurable_const.inner mz).aestronglyMeasurable (c := ‖y‖ * b) ?_
    filter_upwards with o
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bz _) (norm_nonneg _))
  have hmz : @Measurable _ _ zSigma _ Z := hz.comp (Measurable.of_comap_le le_rfl)
  have hd : zSigma ≤ (inferInstance : MeasurableSpace (𝒵 × 𝒳 × ℝ)) := measurable_fst.comap_le
  have hce := condExp_mul_of_stronglyMeasurable_left
    (m := zSigma) (f := fun o => ⟪y, Z o⟫_ℝ) (measurable_const.inner hmz).stronglyMeasurable hh hr
  have hnull : M.P[(fun o => ⟪y, Z o⟫_ℝ) * resid M | zSigma] =ᵐ[M.P] 0 := by
    filter_upwards [hce, he] with o ho h
    simp [ho, h]
  rw [inner_zero_right, ← integral_inner hi]
  refine Eq.trans (b := ∫ o, ((fun w => ⟪y, Z w⟫_ℝ) * resid M) o ∂M.P) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with o
    simp [real_inner_smul_right, mul_comm]
  · rw [← integral_condExp (f := (fun o => ⟪y, Z o⟫_ℝ) * resid M) hd, integral_congr_ae hnull]
    simp

section Saddle

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]


namespace UniformKIV.DE

open UniformKIV.F1L TopologicalSpace

section Events

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar) {μ : ℝ} (hμ : 0 < μ)
    {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)

include hM hμ hn hη0 hη1

omit hM hμ hn hη0 hη1 in
lemma prod_sq_le' {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b) :
    x ^ 2 * y ^ 2 ≤ (a * b) ^ 2 := by
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ hx hxa 2) (pow_le_pow_left₀ hy hyb 2) (by positivity)
    (by nlinarith)

/-- Lemma E.3, first event: `‖Ŝ - S‖ ≤ γ̃1`. -/
lemma ev1 : (sampleLaw M n).real {D | ¬ ‖SHat M n D - S M‖ ≤ gt1 κx κz n η} ≤ η := by
  have _ := hM.1
  have hκx := hM.2.2.2.1
  have hκz := hM.2.2.2.2.1
  have hL := lfun_pos' hη0 hη1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have h := outer_bern M.P (psi_meas M hM hμ) (phi_meas M hM hμ) hκx.le
    (fun o => hM.2.2.2.2.2.2.1 o.2.1) (fun o => hM.2.2.2.2.2.2.2.1 o.1) (mul_pos hκx hκz)
    (σ := κx * κz) (mul_pos hκx hκz) ?_ hn hη0 hη1
  · unfold sampleLaw
    refine le_trans (measureReal_mono (fun D hD => ?_)) h
    simp only [Set.mem_setOf_eq, not_le] at hD ⊢
    refine lt_of_le_of_lt ?_ hD
    have hsn := sqrt_le_n hn
    calc 2 * lfun η * (κx * κz) / Real.sqrt n + lfun η * (2 * (κx * κz)) / n
        ≤ 2 * lfun η * (κx * κz) / Real.sqrt n + lfun η * (2 * (κx * κz)) / Real.sqrt n := by
          gcongr
      _ ≤ gt1 κx κz n η := by
        unfold gt1 kap
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hs.le
        nlinarith [mul_pos hL (mul_pos hκx hκz)]
  · exact int_le_c M.P (Filter.Eventually.of_forall fun o => by
      rw [abs_of_nonneg (by positivity)]
      exact prod_sq_le' (norm_nonneg _) (norm_nonneg _) (hM.2.2.2.2.2.2.1 _)
        (hM.2.2.2.2.2.2.2.1 _))

/-- Lemma E.4: `‖Ŝ_z - S_z‖ ≤ γ̃z`. -/
lemma ev3 : (sampleLaw M n).real {D | ¬ ‖SzHat M n D - Sz M‖ ≤ gtz κz n η} ≤ η := by
  have _ := hM.1
  have hκz := hM.2.2.2.2.1
  have hL := lfun_pos' hη0 hη1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have h := outer_bern M.P (phi_meas M hM hμ) (phi_meas M hM hμ) hκz.le
    (fun o => hM.2.2.2.2.2.2.2.1 o.1) (fun o => hM.2.2.2.2.2.2.2.1 o.1) (mul_pos hκz hκz)
    (σ := κz * κz) (mul_pos hκz hκz) ?_ hn hη0 hη1
  · unfold sampleLaw
    refine le_trans (measureReal_mono (fun D hD => ?_)) h
    simp only [Set.mem_setOf_eq, not_le] at hD ⊢
    refine lt_of_le_of_lt ?_ hD
    have hsn := sqrt_le_n hn
    calc 2 * lfun η * (κz * κz) / Real.sqrt n + lfun η * (2 * (κz * κz)) / n
        ≤ 2 * lfun η * (κz * κz) / Real.sqrt n + lfun η * (2 * (κz * κz)) / Real.sqrt n := by
          gcongr
      _ ≤ gtz κz n η := by
        unfold gtz
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hs.le
        nlinarith [mul_pos hL (mul_pos hκz hκz)]
  · exact int_le_c M.P (Filter.Eventually.of_forall fun o => by
      rw [abs_of_nonneg (by positivity)]
      exact prod_sq_le' (norm_nonneg _) (norm_nonneg _) (hM.2.2.2.2.2.2.2.1 _)
        (hM.2.2.2.2.2.2.2.1 _))

lemma resid_meas : Measurable (resid M) :=
  measurable_snd.snd.sub (measurable_const.inner (psi_meas M hM hμ))

lemma resid_bdd : ∀ᵐ o ∂M.P, ‖resid M o • M.ϕ o.1‖ ≤ σbar * κz := by
  filter_upwards [hM.2.2.2.2.2.2.2.2.2.2.1] with o ho
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ho (hM.2.2.2.2.2.2.2.1 _) (norm_nonneg _) ((abs_nonneg _).trans ho)

/-- Lemma E.3, second event: `‖E_n[ϕ(Z)ε]‖ ≤ γ̃2`. -/
lemma ev2 : (sampleLaw M n).real {D | ¬ ‖EnPhiEps M n D‖ ≤ gt2 κz σbar n η} ≤ η := by
  have _ := hM.1
  have hκz := hM.2.2.2.2.1
  have hσb := hM.2.2.2.2.2.1
  have hL := lfun_pos' hη0 hη1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hB : 0 < σbar * κz := mul_pos hσb hκz
  have h := iid_bern M.P (fun o => resid M o • M.ϕ o.1)
    ((resid_meas M hM hμ hn hη0 hη1).smul (phi_meas M hM hμ)) (resid_mean hM) hB hB
    (resid_bdd M hM hμ hn hη0 hη1) ?_ hn hη0 hη1
  · unfold sampleLaw
    refine le_trans (measureReal_mono (fun D hD => ?_)) h
    simp only [Set.mem_setOf_eq, not_le] at hD ⊢
    refine lt_of_le_of_lt ?_ hD
    have hsn := sqrt_le_n hn
    calc 2 * lfun η * (σbar * κz) / Real.sqrt n + lfun η * (σbar * κz) / n
        ≤ 2 * lfun η * (σbar * κz) / Real.sqrt n + lfun η * (σbar * κz) / Real.sqrt n := by
          gcongr
      _ ≤ gt2 κz σbar n η := by
        unfold gt2
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hs.le
        nlinarith [mul_pos hL hB]
  · exact int_le_c M.P (by
      filter_upwards [resid_bdd M hM hμ hn hη0 hη1] with o ho
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) ho 2)

/-- Lemma E.5: `‖(S_z+µ)^{-1}(Ŝ_z - S_z)‖ ≤ δz`. -/
lemma ev4 : (sampleLaw M n).real {D | ¬ ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ deltaZ M κz n μ η}
    ≤ η := by
  have _ := hM.1
  have hκz := hM.2.2.2.2.1
  have hL := lfun_pos' hη0 hη1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz0 : 0 ≤ nz M μ :=
    (integral_nonneg fun o => sq_nonneg _).trans (nz_bound M hM hμ)
  have hκμ : 0 < κz / μ := div_pos hκz hμ
  set s := Real.sqrt n with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hns : (n : ℝ) = s * s := n_eq_sq
  have hσ : 0 < κz * Real.sqrt (nz M μ) + κz ^ 2 / (μ * s) := by positivity
  have hi : Integrable (fun o => outer (Rz M μ (M.ϕ o.1)) (M.ϕ o.1)) M.P :=
    outer_int M.P (phi_meas M hM hμ) (Rphi_meas M hM hμ) (fun o => hM.2.2.2.2.2.2.2.1 o.1)
      (fun o => Rphi_bdd M hM hμ o.1)
  have h := outer_bern M.P (phi_meas M hM hμ) (Rphi_meas M hM hμ) hκz.le
    (fun o => hM.2.2.2.2.2.2.2.1 o.1) (fun o => Rphi_bdd M hM hμ o.1) (mul_pos hκz hκμ)
    hσ ?_ hn hη0 hη1
  · unfold sampleLaw
    refine le_trans (measureReal_mono (fun D hD => ?_)) h
    simp only [Set.mem_setOf_eq, not_le] at hD ⊢
    have e : Rz M μ ∘L (SzHat M n D - Sz M) = (n : ℝ)⁻¹ • ∑ i, outer (Rz M μ (M.ϕ (D i).1))
        (M.ϕ (D i).1) - ∫ o, outer (Rz M μ (M.ϕ o.1)) (M.ϕ o.1) ∂M.P := by
      ext x
      apply ext_inner_left ℝ
      intro y
      rw [ContinuousLinearMap.comp_apply, ← Rz_sym M hM hμ, ContinuousLinearMap.sub_apply,
        inner_sub_right, real_inner_comm (SzHat M n D x) (Rz M μ y), SzHat_inner, inner_Sz M hM,
        ContinuousLinearMap.sub_apply, inner_sub_right, outer_int_apply M.P hi]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, outer_apply,
        real_inner_smul_right, inner_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_comm (Rz M μ y) (M.ϕ (D i).1), Rz_sym M hM hμ y]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
        simp only
        rw [Rz_sym M hM hμ y, real_inner_comm x (M.ϕ o.1), mul_comm]
    rw [e] at hD
    refine lt_of_le_of_lt ?_ hD
    rw [← hs_def]
    unfold deltaZ
    rw [Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ n), ← hs_def, hns]
    have key : 2 * κz * lfun η * (Real.sqrt (nz M μ) / s + 4 * κz / (s * s * μ)) -
        (2 * lfun η * (κz * Real.sqrt (nz M μ) + κz ^ 2 / (μ * s)) / s +
          lfun η * (2 * (κz * (κz / μ))) / (s * s)) = 4 * lfun η * κz ^ 2 / (μ * (s * s)) := by
      field_simp; ring
    have : 0 ≤ 4 * lfun η * κz ^ 2 / (μ * (s * s)) := by positivity
    linarith
  · have hi2 : Integrable (fun o => ‖Rz M μ (M.ϕ o.1)‖ ^ 2) M.P :=
      intg_bdd M.P ((Rphi_meas M hM hμ).norm.pow_const 2) (C := (κz / μ) ^ 2) fun o => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (Rphi_bdd M hM hμ _) 2
    calc ∫ o, ‖M.ϕ o.1‖ ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P
        ≤ ∫ o, κz ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun o => by positivity)
            (hi2.const_mul _) (Filter.Eventually.of_forall fun o => ?_)
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hM.2.2.2.2.2.2.2.1 _) 2) (by positivity)
      _ = κz ^ 2 * ∫ o, ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P := integral_const_mul _ _
      _ ≤ κz ^ 2 * nz M μ := mul_le_mul_of_nonneg_left (nz_bound M hM hμ) (by positivity)
      _ = (κz * Real.sqrt (nz M μ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hnz0]
      _ ≤ _ := by
        have : 0 ≤ κz * Real.sqrt (nz M μ) := by positivity
        nlinarith [div_pos (pow_pos hκz 2) (mul_pos hμ hs)]

/-- Lemma F.7: `‖(Ŝ_z - S_z)(S_z+µ)^{-1}u‖ ≤ δ'_z ⟪u,(S_z+µ)^{-1}u⟫^{1/2}`, proved as a
Hilbert–Schmidt bound in the weighted space `(H_z, ⟪·,(S_z+µ)^{-1}·⟫)`. -/
lemma ev5 : (sampleLaw M n).real {D | ¬ ∀ u : Hz, ‖(SzHat M n D - Sz M) (Rz M μ u)‖ ≤
    deltaPz M κz n μ η * Real.sqrt ⟪u, Rz M μ u⟫_ℝ} ≤ η := by
  have _ := hM.1
  have hκz := hM.2.2.2.2.1
  have hL := lfun_pos' hη0 hη1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  haveI : Fact (PosDefOp (Rz M μ)) := ⟨Rz_posDef M hM hμ⟩
  letI : MeasurableSpace (WSp (Rz M μ)) := borel _
  haveI : BorelSpace (WSp (Rz M μ)) := ⟨rfl⟩
  have htr0 : 0 ≤ trz1 M μ :=
    (integral_nonneg fun o => Rz_quad_nonneg M hM hμ _).trans (trz1_bound M hM hμ)
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  set s := Real.sqrt n with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hns : (n : ℝ) = s * s := n_eq_sq
  have hfm : Measurable (fun o : 𝒵 × 𝒳 × ℝ => toW (Rz M μ) (M.ϕ o.1)) :=
    (continuous_toW (Rz M μ)).measurable.comp (phi_meas M hM hμ)
  have hfa : ∀ o : 𝒵 × 𝒳 × ℝ, ‖toW (Rz M μ) (M.ϕ o.1)‖ ≤ κz / Real.sqrt μ := by
    intro o
    calc ‖toW (Rz M μ) (M.ϕ o.1)‖ = Real.sqrt ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ := norm_toW _ _
      _ ≤ Real.sqrt (κz ^ 2 / μ) := Real.sqrt_le_sqrt ((Rz_quad_le M hM hμ _).trans
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hM.2.2.2.2.2.2.2.1 _) 2) hμ.le))
      _ = κz / Real.sqrt μ := by rw [Real.sqrt_div' _ hμ.le, Real.sqrt_sq hκz.le]
  have hab : 0 < κz / Real.sqrt μ * κz := by positivity
  have hσ : 0 < κz * Real.sqrt (trz1 M μ) + κz ^ 2 / (Real.sqrt μ * s) := by positivity
  have hi : Integrable (fun o => outer (M.ϕ o.1) (toW (Rz M μ) (M.ϕ o.1))) M.P :=
    outer_int M.P hfm (phi_meas M hM hμ) hfa (fun o => hM.2.2.2.2.2.2.2.1 o.1)
  have h := outer_bern M.P hfm (phi_meas M hM hμ) (div_nonneg hκz.le hsμ.le) hfa
    (fun o => hM.2.2.2.2.2.2.2.1 o.1) hab hσ ?_ hn hη0 hη1
  · unfold sampleLaw
    refine le_trans (measureReal_mono (fun D hD => ?_)) h
    simp only [Set.mem_setOf_eq] at hD ⊢
    rw [← not_le]
    intro hc
    apply hD
    intro u
    have e : (SzHat M n D - Sz M) (Rz M μ u) = ((n : ℝ)⁻¹ • ∑ i, outer (M.ϕ (D i).1)
        (toW (Rz M μ) (M.ϕ (D i).1)) - ∫ o, outer (M.ϕ o.1) (toW (Rz M μ) (M.ϕ o.1)) ∂M.P)
        (toW (Rz M μ) u) := by
      apply ext_inner_left ℝ
      intro y
      rw [ContinuousLinearMap.sub_apply, inner_sub_right,
        real_inner_comm (SzHat M n D (Rz M μ u)) y, SzHat_inner, inner_Sz M hM,
        ContinuousLinearMap.sub_apply, inner_sub_right, outer_int_apply M.P hi]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        real_inner_smul_right, inner_sum, inner_toW]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (outer (M.ϕ (D i).1) (toW (Rz M μ) (M.ϕ (D i).1))) (toW (Rz M μ) u) =
          ⟪toW (Rz M μ) (M.ϕ (D i).1), toW (Rz M μ) u⟫_ℝ • M.ϕ (D i).1 from rfl,
          real_inner_smul_right, inner_toW, real_inner_comm y (M.ϕ (D i).1)]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
        simp only
        rw [← Rz_sym M hM hμ u, real_inner_comm (Rz M μ u) (M.ϕ o.1), mul_comm]
    have hthr : 2 * lfun η * (κz * Real.sqrt (trz1 M μ) + κz ^ 2 / (Real.sqrt μ * s)) / s +
        lfun η * (2 * (κz / Real.sqrt μ * κz)) / n ≤ deltaPz M κz n μ η := by
      unfold deltaPz
      rw [Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ n), ← hs_def,
        Real.sqrt_mul (sq_nonneg κz), Real.sqrt_sq hκz.le, hns]
      have key : 2 * lfun η * (4 * κz ^ 2 / (Real.sqrt μ * (s * s)) +
          κz * Real.sqrt (trz1 M μ) / s) -
          (2 * lfun η * (κz * Real.sqrt (trz1 M μ) + κz ^ 2 / (Real.sqrt μ * s)) / s +
          lfun η * (2 * (κz / Real.sqrt μ * κz)) / (s * s)) =
          4 * lfun η * κz ^ 2 / (Real.sqrt μ * (s * s)) := by
        field_simp; ring
      have : 0 ≤ 4 * lfun η * κz ^ 2 / (Real.sqrt μ * (s * s)) := by positivity
      linarith
    rw [e, ← norm_toW]
    refine ((ContinuousLinearMap.le_opNorm _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (hc.trans hthr) (norm_nonneg _)
  · simp only [norm_toW_sq]
    have hq : Integrable (fun o => ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ) M.P :=
      intg_bdd M.P ((phi_meas M hM hμ).inner (Rphi_meas M hM hμ)) (C := κz ^ 2 / μ) fun o => by
        rw [abs_of_nonneg (Rz_quad_nonneg M hM hμ _)]
        exact (Rz_quad_le M hM hμ _).trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hM.2.2.2.2.2.2.2.1 _) 2) hμ.le)
    calc ∫ o, ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ * ‖M.ϕ o.1‖ ^ 2 ∂M.P
        ≤ ∫ o, ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ * κz ^ 2 ∂M.P := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun o =>
            mul_nonneg (Rz_quad_nonneg M hM hμ _) (by positivity))
            (hq.mul_const _) (Filter.Eventually.of_forall fun o => ?_)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hM.2.2.2.2.2.2.2.1 _) 2) (Rz_quad_nonneg M hM hμ _)
      _ = (∫ o, ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ ∂M.P) * κz ^ 2 := integral_mul_const _ _
      _ ≤ trz1 M μ * κz ^ 2 := mul_le_mul_of_nonneg_right (trz1_bound M hM hμ) (by positivity)
      _ = (κz * Real.sqrt (trz1 M μ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt htr0]; ring
      _ ≤ _ := by
        have : 0 ≤ κz * Real.sqrt (trz1 M μ) := by positivity
        nlinarith [div_pos (pow_pos hκz 2) (mul_pos hsμ hs)]

end Events

end UniformKIV.DE

namespace UniformKIV.DE

open UniformKIV.F1L TopologicalSpace

section Events2

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar) {μ : ℝ} (hμ : 0 < μ)

include hM hμ

lemma Rphi_sq_int : Integrable (fun o => ‖Rz M μ (M.ϕ o.1)‖ ^ 2) M.P := by
  have _ := hM.1
  have hκz := hM.2.2.2.2.1
  exact intg_bdd M.P ((Rphi_meas M hM hμ).norm.pow_const 2) (C := (κz / μ) ^ 2) fun o => by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (Rphi_bdd M hM hμ _) 2

lemma quad_int : Integrable (fun o => ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ) M.P := by
  have _ := hM.1
  exact intg_bdd M.P ((phi_meas M hM hμ).inner (Rphi_meas M hM hμ)) (C := κz ^ 2 / μ) fun o => by
    rw [abs_of_nonneg (Rz_quad_nonneg M hM hμ _)]
    exact (Rz_quad_le M hM hμ _).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hM.2.2.2.2.2.2.2.1 _) 2) hμ.le)

omit hμ in
lemma phi_sq_le (z : 𝒵) : ‖M.ϕ z‖ ^ 2 ≤ κz ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (hM.2.2.2.2.2.2.2.1 z) 2

variable {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
include hn hη0 hη1

/-- Lemma F.5: `E_n‖ϕ(Z_i)ε_i‖² ≤ γ'`. -/
lemma ev6 : (sampleLaw M n).real {D | ¬ (n : ℝ)⁻¹ * ∑ i, ‖resid M (D i) • M.ϕ (D i).1‖ ^ 2 ≤
    gammaP κz σbar n η} ≤ η := by
  have _ := hM.1
  have hκz := hM.2.2.2.2.1
  have hσb := hM.2.2.2.2.2.1
  have hb : ∀ᵐ o ∂M.P, ‖resid M o • M.ϕ o.1‖ ^ 2 ≤ σbar ^ 2 * κz ^ 2 := by
    filter_upwards [resid_bdd M hM hμ hn hη0 hη1] with o ho
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ho 2
  unfold sampleLaw
  refine scal_v1 M.P (fun o => ‖resid M o • M.ϕ o.1‖ ^ 2)
    (((resid_meas M hM hμ hn hη0 hη1).smul (phi_meas M hM hμ)).norm.pow_const 2)
    (b := σbar ^ 2 * κz ^ 2) (m := σbar ^ 2 * κz ^ 2) (by positivity) (fun o => by positivity)
    hb ?_ hn hη0 hη1 ?_
  · exact int_le_c M.P (by
      filter_upwards [hb] with o ho; rw [abs_of_nonneg (by positivity)]; exact ho)
  · apply le_of_eq; unfold gammaP; ring_nf

/-- Lemma F.6: `E_n‖(S_z+µ)^{-1}ϕ(Z_i)ε_i‖² ≤ γ''`. -/
lemma ev7 : (sampleLaw M n).real {D | ¬ (n : ℝ)⁻¹ * ∑ i,
    ‖Rz M μ (resid M (D i) • M.ϕ (D i).1)‖ ^ 2 ≤ gammaPP M κz σbar n μ η} ≤ η := by
  have _ := hM.1
  have hκz := hM.2.2.2.2.1
  have hσb := hM.2.2.2.2.2.1
  have e : ∀ o, ‖Rz M μ (resid M o • M.ϕ o.1)‖ ^ 2 = resid M o ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2 := by
    intro o; rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hb : ∀ᵐ o ∂M.P, ‖Rz M μ (resid M o • M.ϕ o.1)‖ ^ 2 ≤ σbar ^ 2 * κz ^ 2 / μ ^ 2 := by
    filter_upwards [resid_bdd M hM hμ hn hη0 hη1] with o ho
    have h1 := (Rz_norm_le M hM hμ (resid M o • M.ϕ o.1)).trans
      (div_le_div_of_nonneg_right ho hμ.le)
    calc _ ≤ (σbar * κz / μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  unfold sampleLaw
  refine scal_v1 M.P (fun o => ‖Rz M μ (resid M o • M.ϕ o.1)‖ ^ 2)
    (((Rz M μ).continuous.measurable.comp
      ((resid_meas M hM hμ hn hη0 hη1).smul (phi_meas M hM hμ))).norm.pow_const 2)
    (b := σbar ^ 2 * κz ^ 2 / μ ^ 2) (m := σbar ^ 2 * nz M μ) (by positivity)
    (fun o => by positivity) hb ?_ hn hη0 hη1 ?_
  · calc ∫ o, ‖Rz M μ (resid M o • M.ϕ o.1)‖ ^ 2 ∂M.P
        ≤ ∫ o, σbar ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun o => by positivity)
            ((Rphi_sq_int M hM hμ).const_mul _) ?_
          filter_upwards [hM.2.2.2.2.2.2.2.2.2.2.1] with o ho
          rw [e]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ho 2
      _ = σbar ^ 2 * ∫ o, ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P := integral_const_mul _ _
      _ ≤ σbar ^ 2 * nz M μ := mul_le_mul_of_nonneg_left (nz_bound M hM hμ) (by positivity)
  · apply le_of_eq; unfold gammaPP; ring_nf

/-- Lemma F.8 (i), Bernstein part: `E_n‖ϕ(Z_i)‖²‖(S_z+µ)^{-1}ϕ(Z_i)‖²`. -/
lemma ev8 : (sampleLaw M n).real {D | ¬ (n : ℝ)⁻¹ * ∑ i,
    ‖M.ϕ (D i).1‖ ^ 2 * ‖Rz M μ (M.ϕ (D i).1)‖ ^ 2 ≤ κz ^ 2 * nz M μ + 2 * lfun η *
      (2 * κz ^ 4 / (μ ^ 2 * n) + Real.sqrt (κz ^ 6 * nz M μ / (μ ^ 2 * n)))} ≤ η := by
  have _ := hM.1
  have hκz := hM.2.2.2.2.1
  unfold sampleLaw
  refine scal_v2 M.P (fun o => ‖M.ϕ o.1‖ ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2)
    (((phi_meas M hM hμ).norm.pow_const 2).mul ((Rphi_meas M hM hμ).norm.pow_const 2))
    (b := (κz * (κz / μ)) ^ 2) (m := κz ^ 2 * nz M μ) (by positivity)
    (fun o => by positivity) (Filter.Eventually.of_forall fun o => prod_sq_le' (norm_nonneg _)
      (norm_nonneg _) (hM.2.2.2.2.2.2.2.1 _) (Rphi_bdd M hM hμ _)) ?_ hn hη0 hη1 ?_
  · calc ∫ o, ‖M.ϕ o.1‖ ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P
        ≤ ∫ o, κz ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun o => by positivity)
            ((Rphi_sq_int M hM hμ).const_mul _) (Filter.Eventually.of_forall fun o => ?_)
          exact mul_le_mul_of_nonneg_right (phi_sq_le M hM _) (by positivity)
      _ = κz ^ 2 * ∫ o, ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P := integral_const_mul _ _
      _ ≤ κz ^ 2 * nz M μ := mul_le_mul_of_nonneg_left (nz_bound M hM hμ) (by positivity)
  · apply le_of_eq; ring_nf

/-- Lemma F.8 (ii): `E_n‖ψ(X_i)‖²‖(S_z+µ)^{-1}ϕ(Z_i)‖² ≤ δ'''_µ`. -/
lemma ev9 : (sampleLaw M n).real {D | ¬ (n : ℝ)⁻¹ * ∑ i,
    ‖M.ψ (D i).2.1‖ ^ 2 * ‖Rz M μ (M.ϕ (D i).1)‖ ^ 2 ≤ deltaPPPmu M κx κz n μ η} ≤ η := by
  have _ := hM.1
  have hκx := hM.2.2.2.1
  have hκz := hM.2.2.2.2.1
  unfold sampleLaw
  refine scal_v2 M.P (fun o => ‖M.ψ o.2.1‖ ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2)
    (((psi_meas M hM hμ).norm.pow_const 2).mul ((Rphi_meas M hM hμ).norm.pow_const 2))
    (b := (κx * (κz / μ)) ^ 2) (m := κx ^ 2 * nz M μ) (by positivity)
    (fun o => by positivity) (Filter.Eventually.of_forall fun o => prod_sq_le' (norm_nonneg _)
      (norm_nonneg _) (hM.2.2.2.2.2.2.1 _) (Rphi_bdd M hM hμ _)) ?_ hn hη0 hη1 ?_
  · calc ∫ o, ‖M.ψ o.2.1‖ ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P
        ≤ ∫ o, κx ^ 2 * ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun o => by positivity)
            ((Rphi_sq_int M hM hμ).const_mul _) (Filter.Eventually.of_forall fun o => ?_)
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hM.2.2.2.2.2.2.1 _) 2) (by positivity)
      _ = κx ^ 2 * ∫ o, ‖Rz M μ (M.ϕ o.1)‖ ^ 2 ∂M.P := integral_const_mul _ _
      _ ≤ κx ^ 2 * nz M μ := mul_le_mul_of_nonneg_left (nz_bound M hM hμ) (by positivity)
  · apply le_of_eq; unfold deltaPPPmu kap; ring_nf

/-- Lemma F.8 (iii): `E_n‖ϕ(Z_i)‖²⟪ϕ(Z_i),(S_z+µ)^{-1}ϕ(Z_i)⟫ ≤ δ''''_µ`. -/
lemma ev10 : (sampleLaw M n).real {D | ¬ (n : ℝ)⁻¹ * ∑ i,
    ‖M.ϕ (D i).1‖ ^ 2 * ⟪M.ϕ (D i).1, Rz M μ (M.ϕ (D i).1)⟫_ℝ ≤ deltaPPPPmu M κz n μ η} ≤ η := by
  have _ := hM.1
  have hκz := hM.2.2.2.2.1
  have hq : ∀ z, ⟪M.ϕ z, Rz M μ (M.ϕ z)⟫_ℝ ≤ κz ^ 2 / μ := fun z =>
    (Rz_quad_le M hM hμ _).trans (div_le_div_of_nonneg_right (phi_sq_le M hM z) hμ.le)
  unfold sampleLaw
  refine scal_v2 M.P (fun o => ‖M.ϕ o.1‖ ^ 2 * ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ)
    (((phi_meas M hM hμ).norm.pow_const 2).mul ((phi_meas M hM hμ).inner (Rphi_meas M hM hμ)))
    (b := κz ^ 2 * (κz ^ 2 / μ)) (m := κz ^ 2 * trz1 M μ) (by positivity)
    (fun o => mul_nonneg (by positivity) (Rz_quad_nonneg M hM hμ _))
    (Filter.Eventually.of_forall fun o => mul_le_mul (phi_sq_le M hM _) (hq _)
      (Rz_quad_nonneg M hM hμ _) (by positivity)) ?_ hn hη0 hη1 ?_
  · calc ∫ o, ‖M.ϕ o.1‖ ^ 2 * ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ ∂M.P
        ≤ ∫ o, κz ^ 2 * ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ ∂M.P := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun o =>
            mul_nonneg (by positivity) (Rz_quad_nonneg M hM hμ _))
            ((quad_int M hM hμ).const_mul _) (Filter.Eventually.of_forall fun o => ?_)
          exact mul_le_mul_of_nonneg_right (phi_sq_le M hM _) (Rz_quad_nonneg M hM hμ _)
      _ = κz ^ 2 * ∫ o, ⟪M.ϕ o.1, Rz M μ (M.ϕ o.1)⟫_ℝ ∂M.P := integral_const_mul _ _
      _ ≤ κz ^ 2 * trz1 M μ := mul_le_mul_of_nonneg_left (trz1_bound M hM hμ) (by positivity)
  · apply le_of_eq; unfold deltaPPPPmu; ring_nf

end Events2

end UniformKIV.DE

open UniformKIV.DE in
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (μ η : ℝ) (hμ : 0 < μ) (hη0 : 0 < η) (hη1 : η < 1) :
    (sampleLaw M n {D | ¬ F1Good M κx κz σbar n D μ η}).toReal ≤ 10 * η := by
  have _ := hM.1
  haveI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  change (sampleLaw M n).real _ ≤ _
  have h := ur (ur (ur (ur (ur (ur (ur (ur (ur
    (ev1 M hM hμ hn hη0 hη1) (ev2 M hM hμ hn hη0 hη1)) (ev3 M hM hμ hn hη0 hη1))
    (ev4 M hM hμ hn hη0 hη1)) (ev5 M hM hμ hn hη0 hη1)) (ev6 M hM hμ hn hη0 hη1))
    (ev7 M hM hμ hn hη0 hη1)) (ev8 M hM hμ hn hη0 hη1)) (ev9 M hM hμ hn hη0 hη1))
    (ev10 M hM hμ hn hη0 hη1)
  refine le_trans (measureReal_mono (fun D hD => ?_)) (h.trans_eq (by ring))
  simp only [Set.mem_setOf_eq, F1Good] at hD
  simp only [Set.mem_union, Set.mem_setOf_eq]
  tauto
