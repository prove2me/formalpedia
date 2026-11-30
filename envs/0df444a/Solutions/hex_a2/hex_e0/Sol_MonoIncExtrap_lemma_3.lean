-- Prove2me | solution 1 for MonoIncExtrap.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T09:57:04.906408+00:00
-- url     : https://prove2.me/submissions/b3cebe09-2a00-4a04-bcf7-9567ac378522

import Definitions.hex_df.hex_3a.Def_MonoIncExtrap_Algorithm1

open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap MonoIncExtrap.Alg1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem step_bounds {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N k} (hx : IsPrefix I x γ N k) :
    ∀ i ≤ k, 0 < γ i ∧ γ i ≤ I.γ0 := by
  intro i
  induction i with
  | zero => simp [hx.γ_zero, h.γ0_pos]
  | succ i ih =>
    intro hi
    have hp := (ih (by omega)).1
    rw [hx.γ_succ i (by omega), Input.step]
    have hm := lt_min h.γ0_pos (mul_pos (inv_pos.mpr h.δ_pos) hp)
    exact ⟨mul_pos hm (pow_pos h.δ_pos _),
      (mul_le_of_le_one_right hm.le (pow_le_one₀ h.δ_pos.le h.δ_lt_one.le)).trans (min_le_left ..)⟩

private theorem eta_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) : I.η < 1 / 3 := by
  have hν := h.ν_le
  have hp : 0 < 1 + I.ν := by linarith [h.ν_pos]
  have hη := (lt_div_iff₀ hp).mp h.η_lt
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg1.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg1.Standing B I xstar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {γ : ℕ → ℝ} {n' : ℕ → ℕ} {t : ℕ}
    (hx : Alg1.IsPrefix I x γ n' t) (ht : 1 ≤ t) :
    Alg1.vSeq I x γ t ∈ sumOp I.F B (x (t + 1)) ∧
      Alg1.vSeq I x γ t =
        (Alg1.gammaTilde I γ t)⁻¹ •
          (x t - x (t + 1) + Alg1.gammaTilde I γ t • Alg1.DeltaTilde I x γ (t + 1)
            - (Alg1.gammaTilde I γ t * Alg1.betaSeq I γ t) • Alg1.DeltaTilde I x γ t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hp := (step_bounds hI hx s (by omega)).1
  have hg := (step_bounds hI hx (s+1) le_rfl).1
  have he : 0 < 1 - I.η := by linarith [eta_bound hI]
  let u := x (s+1) + I.alpha (γ s) (γ (s+1)) • (x (s+1) - x s)
    - γ (s+1) • (I.F (x (s+1)) + I.beta (γ s) (γ (s+1)) • (I.F (x (s+1)) - I.F (x s)))
  have hxnext : x (s+2) = I.J (γ (s+1)) u := hx.x_succ s (by omega)
  have hb := hI.resolvent (γ (s+1)) hg u
  rw [← hxnext] at hb
  constructor
  · refine ⟨_, hb, ?_⟩
    simp only [vSeq, alphaSeq, betaSeq, Delta, Nat.add_one_sub_one, u]
    match_scalars <;> field_simp <;> ring
  · simp only [vSeq, alphaSeq, betaSeq, Input.alpha, DeltaTilde, gammaTilde,
      Nat.add_one_sub_one]
    match_scalars <;> field_simp <;> ring
