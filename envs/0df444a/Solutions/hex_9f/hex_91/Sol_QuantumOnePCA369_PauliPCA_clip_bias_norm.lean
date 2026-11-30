-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.clip_bias_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:49.246522+00:00
-- url     : https://prove2.me/submissions/98bbc6d9-8938-4641-9aa9-b4ac552148ca

import Mathlib
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.CLaux
open QuantumOnePCA369.PauliPCA
lemma clip_continuous (μ : ℝ) : Continuous (clip μ) := by
  unfold clip
  exact continuous_const.min (continuous_id.max continuous_const)
lemma clip_upper (μ x : ℝ) (hμ : 0 < μ) : x - clip μ x ≤ 1 / μ * (x * x) := by
  unfold clip
  have hx2 : 0 ≤ x * x := mul_self_nonneg x
  have h0 : 0 ≤ 1 / μ * (x * x) := by positivity
  rcases le_or_gt x μ with h1 | h1
  · rcases le_or_gt (-μ) x with h2 | h2
    · rw [max_eq_left h2, min_eq_right h1, sub_self]; exact h0
    · rw [max_eq_right h2.le, min_eq_right (by linarith)]; linarith
  · rw [max_eq_left (by linarith), min_eq_left h1.le]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hμ]
    nlinarith [sq_nonneg (x - μ)]
lemma clip_lower (μ x : ℝ) (hμ : 0 < μ) : -(1 / μ * (x * x)) ≤ x - clip μ x := by
  unfold clip
  have h0 : 0 ≤ 1 / μ * (x * x) := mul_nonneg (by positivity) (mul_self_nonneg x)
  rcases le_or_gt x μ with h1 | h1
  · rcases le_or_gt (-μ) x with h2 | h2
    · rw [max_eq_left h2, min_eq_right h1, sub_self]; linarith
    · rw [max_eq_right h2.le, min_eq_right (by linarith)]
      have : -(x * x) ≤ μ * (x + μ) := by nlinarith [sq_nonneg (x + μ)]
      rw [div_mul_eq_mul_div, one_mul, ← neg_div, div_le_iff₀ hμ]
      nlinarith
  · rw [max_eq_left (by linarith), min_eq_left h1.le]; linarith
theorem clip_loewner {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (μ : ℝ)
    (hμ : 0 < μ) :
    -((1 / μ) • (X * X)) ≤ X - cfc (clip μ) X ∧ X - cfc (clip μ) X ≤ (1 / μ) • (X * X) := by
  have hXs : IsSelfAdjoint X := hX
  have hc := (clip_continuous μ).continuousOn (s := spectrum ℝ X)
  have e1 : X - cfc (clip μ) X = cfc (fun x => x - clip μ x) X := by
    rw [cfc_sub (fun x => x) (clip μ) X, cfc_id' ℝ X]
  have e2 : (1 / μ) • (X * X) = cfc (fun x => 1 / μ * (x * x)) X := by
    rw [cfc_const_mul (1 / μ) (fun x => x * x) X, cfc_mul (fun x => x) (fun x => x) X,
      cfc_id' ℝ X]
  have e3 : -((1 / μ) • (X * X)) = cfc (fun x => -(1 / μ * (x * x))) X := by
    rw [cfc_neg (fun x => 1 / μ * (x * x)) X, e2]
  rw [e1, e3, e2]
  constructor
  · exact cfc_mono (fun x _ => clip_lower μ x hμ)
  · exact cfc_mono (fun x _ => clip_upper μ x hμ)
end QuantumOnePCA369.PauliPCA.CLaux
namespace QuantumOnePCA369.PauliPCA.CBaux
open QuantumOnePCA369.PauliPCA
theorem norm_le_of_sandwich {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {a b : A} (ha : IsSelfAdjoint a) (hb : 0 ≤ b) (h1 : -b ≤ a) (h2 : a ≤ b) :
    ‖a‖ ≤ ‖b‖ := by
  have hbs : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb
  have hbr : b ≤ algebraMap ℝ A ‖b‖ := hbs.le_algebraMap_norm_self
  have hup : a ≤ algebraMap ℝ A ‖b‖ := h2.trans hbr
  have hlo : algebraMap ℝ A (-‖b‖) ≤ a := by
    rw [map_neg]
    exact (neg_le_neg hbr).trans h1
  rw [le_algebraMap_iff_spectrum_le ha] at hup
  rw [algebraMap_le_iff_le_spectrum ha] at hlo
  by_cases hnt : Nontrivial A
  · rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum ha with h | h
    · exact hup _ h
    · have := hlo _ h; linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim a 0, norm_zero]
    exact norm_nonneg _
theorem clip_bias {d : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ ω, (X ω).IsHermitian) (μ : ℝ) (hμ : 0 < μ) :
    ‖∑ ω, p ω • (X ω - cfc (clip μ) (X ω))‖ ≤ (1 / μ) * ‖∑ ω, p ω • (X ω * X ω)‖ := by
  set S := ∑ ω, p ω • (X ω * X ω) with hS
  set D := ∑ ω, p ω • (X ω - cfc (clip μ) (X ω)) with hD
  have hsq : ∀ ω, 0 ≤ X ω * X ω := by
    intro ω
    have : X ω * X ω = star (X ω) * X ω := by
      rw [show star (X ω) = X ω from (hX ω)]
    rw [this]; exact star_mul_self_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ω _ => smul_nonneg (hp ω) (hsq ω)
  have hB0 : 0 ≤ (1 / μ) • S := smul_nonneg (by positivity) hS0
  have hDs : IsSelfAdjoint D := by
    refine isSelfAdjoint_sum _ fun ω _ => ?_
    refine IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) ?_
    exact (hX ω).isSelfAdjoint.sub (cfc_predicate _ _)
  have hb := fun ω => CLaux.clip_loewner (X ω) (hX ω) μ hμ
  have h2 : D ≤ (1 / μ) • S := by
    rw [hS, Finset.smul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [smul_comm]
    exact smul_le_smul_of_nonneg_left (hb ω).2 (hp ω)
  have h1 : -((1 / μ) • S) ≤ D := by
    rw [hS, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [smul_comm, ← smul_neg]
    exact smul_le_smul_of_nonneg_left (hb ω).1 (hp ω)
  have := norm_le_of_sandwich hDs hB0 h1 h2
  rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at this
end QuantumOnePCA369.PauliPCA.CBaux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∀ {d : ℕ} {Ω : Type} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∀ (X : Ω → Matrix (Fin d) (Fin d) ℂ), (∀ ω, (X ω).IsHermitian) → ∀ μ : ℝ, 0 < μ → ‖∑ ω, p ω • (X ω - cfc (clip μ) (X ω))‖ ≤ (1 / μ) * ‖∑ ω, p ω • (X ω * X ω)‖ := by
  intro d Ω _ p hp X hX μ hμ
  exact QuantumOnePCA369.PauliPCA.CBaux.clip_bias p hp X hX μ hμ
