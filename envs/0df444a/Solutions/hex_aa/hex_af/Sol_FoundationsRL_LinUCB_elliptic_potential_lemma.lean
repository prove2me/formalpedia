-- Prove2me | solution 1 for FoundationsRL.LinUCB.elliptic_potential_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:20:43.012988+00:00
-- url     : https://prove2.me/submissions/32626d19-5f29-456e-af84-06f80ac51e4c

import Mathlib
import Definitions.hex_fa.hex_1b.Def_FoundationsRL_LinUCB_ellipNormSq
import Theorems.hex_90.hex_0f.Thm_BanditAlgorithm_elliptical_potential_lemma

open Matrix FoundationsRL.LinUCB

theorem X10EPL.sum_mulVec {d : ℕ} (b : ℕ → Fin d → ℝ) (t : ℕ) (y : Fin d → ℝ) :
    (∑ s ∈ Finset.range t, vecMulVec (b s) (b s)) *ᵥ y =
      ∑ s ∈ Finset.range t, (b s ⬝ᵥ y) • b s := by
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul]

theorem X10EPL.quad {d : ℕ} (b : ℕ → Fin d → ℝ) (t : ℕ) (y : Fin d → ℝ) :
    y ⬝ᵥ ((∑ s ∈ Finset.range t, vecMulVec (b s) (b s)) *ᵥ y) =
      ∑ s ∈ Finset.range t, (b s ⬝ᵥ y) ^ 2 := by
  rw [X10EPL.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, sq]

theorem X10EPL.det_ne {d : ℕ} (b : ℕ → Fin d → ℝ) (t : ℕ) :
    (1 + ∑ s ∈ Finset.range t, vecMulVec (b s) (b s)).det ≠ 0 := by
  intro h
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : y ⬝ᵥ ((1 + ∑ s ∈ Finset.range t, vecMulVec (b s) (b s)) *ᵥ y) = 0 := by
    rw [hy, dotProduct_zero]
  rw [add_mulVec, one_mulVec, dotProduct_add, X10EPL.quad] at h1
  have h2 : 0 ≤ ∑ s ∈ Finset.range t, (b s ⬝ᵥ y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ y ⬝ᵥ y := dotProduct_self_star_nonneg y
  have h4 : y ⬝ᵥ y = 0 := by linarith
  exact hy0 (dotProduct_self_eq_zero.1 h4)

theorem X10EPL.term_le {d : ℕ} (b : ℕ → Fin d → ℝ) (t : ℕ) (x : Fin d → ℝ) :
    x ⬝ᵥ ((1 + ∑ s ∈ Finset.range t, vecMulVec (b s) (b s))⁻¹ *ᵥ x) ≤ x ⬝ᵥ x := by
  set A := ∑ s ∈ Finset.range t, vecMulVec (b s) (b s) with hA
  set y := (1 + A)⁻¹ *ᵥ x with hy
  have hdet : IsUnit (1 + A).det := isUnit_iff_ne_zero.2 (X10EPL.det_ne b t)
  have hx : x = y + A *ᵥ y := by
    have : (1 + A) *ᵥ y = x := by
      rw [hy, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [← this, add_mulVec, one_mulVec]
  have hq : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
    rw [hA, X10EPL.quad]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAA : 0 ≤ (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := dotProduct_self_star_nonneg _
  have hc : (A *ᵥ y) ⬝ᵥ y = y ⬝ᵥ (A *ᵥ y) := dotProduct_comm _ _
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [add_dotProduct, dotProduct_add]
  rw [hc]
  linarith

theorem solution {d : ℕ} (hd : 0 < d) (T : ℕ) (a : ℕ → Fin d → ℝ)
    (ha : ∀ t < T, a t ⬝ᵥ a t ≤ 1) :
    ∑ t ∈ Finset.range T,
        ellipNormSq (1 + ∑ s ∈ Finset.range t, vecMulVec (a s) (a s))⁻¹ (a t) ≤
      2 * d * Real.log (1 + T / d) := by
  let b : ℕ → Fin d → ℝ := fun s => a (s - 1)
  have hb : ∀ s, b (s + 1) = a s := fun s => by simp [b]
  have hL : ∀ t ∈ Finset.range T, Real.sqrt (b (t + 1) ⬝ᵥ b (t + 1)) ≤ 1 := by
    intro t ht
    rw [hb, Real.sqrt_le_one]
    exact ha t (Finset.mem_range.1 ht)
  obtain ⟨h1, h2⟩ := BanditAlgorithm.elliptical_potential_lemma (n := T) hd
    Matrix.PosDef.one b hL
  simp only [hb] at h1 h2
  have hmin : ∀ t ∈ Finset.range T,
      ellipNormSq (1 + ∑ s ∈ Finset.range t, vecMulVec (a s) (a s))⁻¹ (a t) =
        min 1 (a t ⬝ᵥ (1 + ∑ s ∈ Finset.range t, vecMulVec (a s) (a s))⁻¹ *ᵥ a t) := by
    intro t ht
    unfold ellipNormSq
    rw [min_eq_right]
    exact (X10EPL.term_le a t (a t)).trans (ha t (Finset.mem_range.1 ht))
  rw [Finset.sum_congr rfl hmin]
  refine h1.trans (h2.trans (le_of_eq ?_))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [det_one, trace_one, Fintype.card_fin, Real.one_rpow, mul_one, one_pow]
  congr 1
  rw [add_div, div_self hdR.ne']
