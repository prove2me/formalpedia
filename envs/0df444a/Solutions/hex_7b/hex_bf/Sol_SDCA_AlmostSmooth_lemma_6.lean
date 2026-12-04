-- Prove2me | solution 1 for SDCA.AlmostSmooth.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:34:45.014437+00:00
-- url     : https://prove2.me/submissions/294c3164-4c20-409f-bcad-a80c6a17f06f

import Mathlib
import Definitions.hex_37.hex_8a.Def_SDCA_AlmostSmooth_Model

open SDCA.AlmostSmooth

theorem sdca_lemma6_conj_top (φ : ℝ → ℝ) (L : ℝ) (hL : ∀ a b : ℝ, |φ a - φ b| ≤ L * |a - b|)
    (u : ℝ) (hu : L < |u|) : SDCA.Lipschitz.conj φ u = ⊤ := by
  have hL0 : 0 ≤ L := by
    have := hL 0 1
    norm_num at this
    exact (abs_nonneg _).trans this
  have hupos : 0 < |u| := lt_of_le_of_lt hL0 hu
  have hd : 0 < |u| * (|u| - L) := mul_pos hupos (by linarith)
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  unfold SDCA.Lipschitz.conj
  rw [lt_iSup_iff]
  set t : ℝ := (|M| + |φ 0| + 1) / (|u| * (|u| - L)) with ht
  have ht0 : 0 ≤ t := by positivity
  have htd : t * (|u| * (|u| - L)) = |M| + |φ 0| + 1 := by
    rw [ht]; exact div_mul_cancel₀ _ hd.ne'
  refine ⟨t * u, ?_⟩
  rw [EReal.coe_lt_coe_iff]
  have h1 := hL (t * u) 0
  have h2 : |t * u - 0| = t * |u| := by rw [sub_zero, abs_mul, abs_of_nonneg ht0]
  rw [h2] at h1
  have h3 : φ (t * u) ≤ φ 0 + L * (t * |u|) := by
    have := (abs_le.mp h1).2; linarith
  have h4 : t * u * u = t * |u| * |u| := by
    rw [mul_assoc, mul_assoc, ← sq, ← sq, sq_abs]
  have h5 : M ≤ |M| := le_abs_self M
  have h6 : φ 0 ≤ |φ 0| := le_abs_self _
  nlinarith

theorem sdca_lemma6_bound (φ : ℝ → ℝ) (L : ℝ) (hL : ∀ a b : ℝ, |φ a - φ b| ≤ L * |a - b|)
    (a : ℝ) (ha : SDCA.Lipschitz.conj φ (-a) ≠ ⊤) : |a| ≤ L := by
  by_contra h
  push Not at h
  exact ha (sdca_lemma6_conj_top φ L hL (-a) (by rwa [abs_neg]))

theorem solution {d n : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, ‖x i‖ ≤ 1) (φ : Fin n → ℝ → ℝ) (L : ℝ)
    (hL : ∀ i, ∀ a b : ℝ, |φ i a - φ i b| ≤ L * |a - b|) (lam : ℝ) (hlam : 0 < lam)
    (γ : Fin n → ℝ) (hγ : ∀ i, 0 ≤ γ i) (α αstar : Fin n → ℝ) (hα : Feasible φ α)
    (hstar : Feasible φ αstar) (s : ℝ) (hs : 0 < s) :
    (1 / (n : ℝ)) * ∑ i, (‖x i‖ ^ 2 - γ i * lam * n / s) * (αstar i - α i) ^ 2 ≤
      4 * L ^ 2 * (countBelow γ (s / (lam * n)) : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ i, (‖x i‖ ^ 2 - γ i * lam * n / s) * (αstar i - α i) ^ 2 ≤
      if γ i < s / (lam * n) then 4 * L ^ 2 else 0 := by
    intro i
    have hsq : 0 ≤ (αstar i - α i) ^ 2 := sq_nonneg _
    have hxi : ‖x i‖ ^ 2 ≤ 1 := by
      have := norm_nonneg (x i); nlinarith [hx i]
    have hpos : 0 ≤ γ i * lam * n / s := by
      have := hγ i; positivity
    split_ifs with hlt
    · have h1 := sdca_lemma6_bound (φ i) L (hL i) (α i) (hα i)
      have h2 := sdca_lemma6_bound (φ i) L (hL i) (αstar i) (hstar i)
      have h3 : (αstar i - α i) ^ 2 ≤ 4 * L ^ 2 := by
        have : |αstar i - α i| ≤ 2 * L := (abs_sub _ _).trans (by linarith)
        have h0 : 0 ≤ |αstar i - α i| := abs_nonneg _
        rw [← sq_abs]; nlinarith
      have : ‖x i‖ ^ 2 - γ i * lam * n / s ≤ 1 := by linarith
      have h4 : 0 ≤ 4 * L ^ 2 := by positivity
      nlinarith [norm_nonneg (x i)]
    · push Not at hlt
      have hge : 1 ≤ γ i * lam * n / s := by
        rw [div_le_iff₀ (by positivity)] at hlt
        rw [le_div_iff₀ hs]; nlinarith
      have : ‖x i‖ ^ 2 - γ i * lam * n / s ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg this hsq
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
  have hc : ((Finset.univ.filter (fun i => γ i < s / (lam * n))).card : ℝ) =
      (countBelow γ (s / (lam * n)) : ℝ) := rfl
  rw [hc] at hsum
  rw [one_div_mul_eq_div, div_le_div_iff_of_pos_right hnR]
  linarith
