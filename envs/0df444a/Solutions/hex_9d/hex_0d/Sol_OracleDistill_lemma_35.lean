-- Prove2me | solution 1 for OracleDistill.lemma_35
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:31:01.054679+00:00
-- url     : https://prove2.me/submissions/7eb65b4e-6e72-4771-8eb5-92cf2998ec28

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill in
theorem OD35_zOn_mulVec {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Bits n)
    (v : Bits n × E → ℂ) : (zOn a : Matrix (Bits n × E) (Bits n × E) ℂ) *ᵥ v =
      fun i => sgn a i.1 * v i := by
  funext ⟨z, e⟩
  simp [zOn, zStr, mulVec, dotProduct, Fintype.sum_prod_type, diagonal_apply, one_apply,
    ]

open OracleDistill in
theorem OD35_piOn_mulVec {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (z : Bits n)
    (v : Bits n × E → ℂ) : (piOn z : Matrix (Bits n × E) (Bits n × E) ℂ) *ᵥ v =
      fun i => if i.1 = z then v i else 0 := by
  funext ⟨z', e⟩
  by_cases h : z' = z
  · subst h; simp [piOn, proj, ket, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
  · simp [piOn, proj, ket, mulVec, dotProduct, one_apply, h]

theorem solution {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (OracleDistill.Bits n × E) (OracleDistill.Bits n × E) ℂ) (hP : OracleDistill.IsProj P)
    (C : Matrix (OracleDistill.Kr n r) (OracleDistill.Kr n r) ℂ)
    (hKLC : OracleDistill.KLC r P C) (ψ : OracleDistill.Bits n × E → ℂ)
    (hψ : OracleDistill.IsUnitVec ψ) (hψP : P *ᵥ ψ = ψ) :
    C = (Matrix.of fun a b : OracleDistill.Kr n r => ∑ z : OracleDistill.Bits n,
      (((OracleDistill.ip ψ (OracleDistill.piOn z *ᵥ ψ)).re * OracleDistill.vchar r z a *
        OracleDistill.vchar r z b : ℝ) : ℂ)) ∧ C.PosSemidef := by
  open OracleDistill in
  -- weights p_ψ(z)
  set w : Bits n → ℝ := fun z => ∑ e : E, ‖ψ (z, e)‖ ^ 2 with hw
  have hpi : ∀ z, ip ψ (piOn z *ᵥ ψ) = (w z : ℂ) := by
    intro z
    simp only [ip, OD35_piOn_mulVec, Fintype.sum_prod_type, hw]
    push_cast
    rw [Finset.sum_eq_single z (fun z' _ h => by simp [h]) (by simp)]
    simp [Complex.conj_mul']
  have hsgn : ∀ (a : Bits n) z, sgn a z = ((-1 : ℝ) ^ dotB a z : ℝ) := by
    intro a z; simp [sgn]
  have hC : ∀ a b : Kr n r, C a b = ∑ z, ((w z * vchar r z a * vchar r z b : ℝ) : ℂ) := by
    intro a b
    have hrow : star ψ ᵥ* P = star ψ := by
      calc star ψ ᵥ* P = star ψ ᵥ* Pᴴ := by rw [hP.1]
        _ = star (P *ᵥ ψ) := (Matrix.star_mulVec _ _).symm
        _ = star ψ := by rw [hψP]
    have hnorm : star ψ ⬝ᵥ ψ = 1 := by
      have : ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hψ]; simp
      rw [← this]; push_cast; simp [dotProduct, Complex.conj_mul']
    have h : star ψ ⬝ᵥ ((P * (zOn a.1 * zOn b.1) * P) *ᵥ ψ) = star ψ ⬝ᵥ ((C a b • P) *ᵥ ψ) := by
      rw [hKLC a b]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hψP, dotProduct_mulVec, hrow, smul_mulVec, hψP,
      dotProduct_smul, hnorm, smul_eq_mul, mul_one, ← mulVec_mulVec, OD35_zOn_mulVec,
      OD35_zOn_mulVec] at h
    rw [← h]
    simp only [dotProduct, Fintype.sum_prod_type, hsgn, hw, vchar, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Complex.conj_mul', ← Complex.star_def]
    ring
  have hEq : C = (Matrix.of fun a b : Kr n r => ∑ z : Bits n,
      (((ip ψ (piOn z *ᵥ ψ)).re * vchar r z a * vchar r z b : ℝ) : ℂ)) := by
    ext a b; simp only [of_apply, hpi, Complex.ofReal_re, hC]
  refine ⟨hEq, ?_⟩
  have hsum : C = ∑ z, (w z : ℂ) • vecMulVec (fun a => (vchar r z a : ℂ))
      (star fun a => (vchar r z a : ℂ)) := by
    ext a b
    rw [hC, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [vecMulVec_apply]
    ring
  rw [hsum]
  exact posSemidef_sum _ fun z _ => (posSemidef_vecMulVec_self_star _).smul
    (Complex.zero_le_real.mpr (Finset.sum_nonneg fun e _ => by positivity))
