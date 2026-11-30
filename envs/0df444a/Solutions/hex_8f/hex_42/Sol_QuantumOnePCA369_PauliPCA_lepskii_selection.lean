-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lepskii_selection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:17:04.540691+00:00
-- url     : https://prove2.me/submissions/c324184d-4a4d-460a-a764-74010fa4445a

import Mathlib
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.LSaux
open QuantumOnePCA369.PauliPCA
theorem lepskii_select {E : Type} [PseudoMetricSpace E] (Xh : ℕ → E) (T : E) (t : ℕ → ℝ)
    (I istar i0 : ℕ) (ht : Monotone t) (hstar : istar ≤ I)
    (hgood : ∀ i, istar ≤ i → i ≤ I → dist (Xh i) T ≤ 4 * t i)
    (hi0 : ∀ i, i0 < i → i ≤ I → dist (Xh i0) (Xh i) ≤ 8 * t i)
    (hmin : ∀ j, j < i0 → ¬ ∀ i, j < i → i ≤ I → dist (Xh j) (Xh i) ≤ 8 * t i) :
    i0 ≤ istar ∧ dist (Xh i0) T ≤ 12 * t istar := by
  have hPstar : ∀ i, istar < i → i ≤ I → dist (Xh istar) (Xh i) ≤ 8 * t i := by
    intro i hi hiI
    have h1 := hgood istar le_rfl hstar
    have h2 := hgood i hi.le hiI
    have h3 : t istar ≤ t i := ht hi.le
    calc dist (Xh istar) (Xh i) ≤ dist (Xh istar) T + dist T (Xh i) := dist_triangle _ _ _
      _ = dist (Xh istar) T + dist (Xh i) T := by rw [dist_comm T]
      _ ≤ 8 * t i := by linarith
  have hle : i0 ≤ istar := by
    by_contra h
    push Not at h
    exact hmin istar h hPstar
  refine ⟨hle, ?_⟩
  have h1 := hgood istar le_rfl hstar
  have ht0 : 0 ≤ t istar := by
    have := dist_nonneg (x := Xh istar) (y := T); linarith
  rcases hle.lt_or_eq with hlt | heq
  · have h2 := hi0 istar hlt hstar
    calc dist (Xh i0) T ≤ dist (Xh i0) (Xh istar) + dist (Xh istar) T := dist_triangle _ _ _
      _ ≤ 12 * t istar := by linarith
  · rw [heq]; linarith
lemma clip_sq_le_scalar (μ x : ℝ) (hμ : 0 < μ) : clip μ x * clip μ x ≤ x * x := by
  unfold clip
  rcases le_or_gt x μ with h1 | h1
  · rcases le_or_gt (-μ) x with h2 | h2
    · rw [max_eq_left h2, min_eq_right h1]
    · rw [max_eq_right h2.le, min_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith), min_eq_left h1.le]; nlinarith
theorem clip_sq_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (μ : ℝ)
    (hμ : 0 < μ) : cfc (clip μ) X * cfc (clip μ) X ≤ X * X := by
  have hXs : IsSelfAdjoint X := hX
  have hc : Continuous (clip μ) := by
    unfold clip
    exact continuous_const.min (continuous_id.max continuous_const)
  have hco := hc.continuousOn (s := spectrum ℝ X)
  have e1 : cfc (clip μ) X * cfc (clip μ) X = cfc (fun x => clip μ x * clip μ x) X := by
    rw [cfc_mul (clip μ) (clip μ) X]
  have e2 : X * X = cfc (fun x : ℝ => x * x) X := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) X, cfc_id' ℝ X]
  rw [e1, e2]
  exact cfc_mono (fun x _ => clip_sq_le_scalar μ x hμ)
end QuantumOnePCA369.PauliPCA.LSaux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∀ {E : Type} [PseudoMetricSpace E] (Xh : ℕ → E) (T : E) (t : ℕ → ℝ) (I istar i0 : ℕ),
      Monotone t → istar ≤ I →
      (∀ i, istar ≤ i → i ≤ I → dist (Xh i) T ≤ 4 * t i) →
      (∀ i, i0 < i → i ≤ I → dist (Xh i0) (Xh i) ≤ 8 * t i) →
      (∀ j, j < i0 → ¬ ∀ i, j < i → i ≤ I → dist (Xh j) (Xh i) ≤ 8 * t i) →
      i0 ≤ istar ∧ dist (Xh i0) T ≤ 12 * t istar := by
  intro E _ Xh T t I istar i0 ht hs hg hi0 hmin
  exact QuantumOnePCA369.PauliPCA.LSaux.lepskii_select Xh T t I istar i0 ht hs hg hi0 hmin
