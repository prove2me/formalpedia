-- Prove2me | solution 1 for OracleDistill.lemma_36
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:40:11.93243+00:00
-- url     : https://prove2.me/submissions/8e3fcb6f-9418-47b0-bb01-1a99cd306437

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill in
theorem OD36_zOn_mulVec {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Bits n)
    (v : Bits n × E → ℂ) : (zOn a : Matrix (Bits n × E) (Bits n × E) ℂ) *ᵥ v =
      fun i => sgn a i.1 * v i := by
  funext ⟨z, e⟩
  simp [zOn, zStr, mulVec, dotProduct, Fintype.sum_prod_type, diagonal_apply, one_apply]

open OracleDistill in
theorem OD36_piOn_mulVec {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (z : Bits n)
    (v : Bits n × E → ℂ) : (piOn z : Matrix (Bits n × E) (Bits n × E) ℂ) *ᵥ v =
      fun i => if i.1 = z then v i else 0 := by
  funext ⟨z', e⟩
  by_cases h : z' = z
  · subst h; simp [piOn, proj, ket, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
  · simp [piOn, proj, ket, mulVec, dotProduct, one_apply, h]

open OracleDistill in
theorem OD36_piOn_herm {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (z : Bits n) :
    (piOn z : Matrix (Bits n × E) (Bits n × E) ℂ)ᴴ = piOn z := by
  ext ⟨a, e⟩ ⟨b, f⟩
  simp [piOn, proj, ket, conjTranspose_apply, kroneckerMap_apply, one_apply]
  by_cases h1 : f = e
  · subst h1; by_cases h2 : a = z <;> by_cases h3 : b = z <;> simp [h2, h3]
  · simp [h1, Ne.symm h1]

theorem solution {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (OracleDistill.Bits n × E) (OracleDistill.Bits n × E) ℂ)
    (hP : OracleDistill.IsProj P) (C : Matrix (OracleDistill.Kr n r) (OracleDistill.Kr n r) ℂ)
    (hKLC : OracleDistill.KLC r P C) (z : OracleDistill.Bits n) :
    ((OracleDistill.christoffel C z : ℂ) • P - P * OracleDistill.piOn z * P).PosSemidef := by
  open OracleDistill in
  have hPP : Pᴴ * P = P := by rw [hP.1, hP.2]
  have hsgn : ∀ (a : Bits n) y, sgn a y = ((-1 : ℝ) ^ dotB a y : ℝ) := by
    intro a y; simp [sgn]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · unfold IsHermitian
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hP.1,
      OD36_piOn_herm, Complex.star_def, Complex.conj_ofReal, mul_assoc]
  intro x
  set y := P *ᵥ x with hy
  set nx : ℝ := ∑ i, ‖y i‖ ^ 2 with hnx
  set px : ℝ := ∑ i, if i.1 = z then ‖y i‖ ^ 2 else 0 with hpx
  have hstar : ∀ v : Bits n × E → ℂ, star x ⬝ᵥ (P *ᵥ v) = star y ⬝ᵥ v := by
    intro v
    rw [dotProduct_mulVec, hy, star_mulVec, hP.1]
  have hnorm : star y ⬝ᵥ y = (nx : ℂ) := by
    rw [hnx]; push_cast; simp [dotProduct, Complex.conj_mul']
  have hyy : star x ⬝ᵥ (P *ᵥ x) = (nx : ℂ) := by
    conv_lhs => rw [← hP.2, ← mulVec_mulVec]
    rw [hstar, hnorm]
  -- KLC read on y
  have hK : ∀ a b : Kr n r, C a b * (nx : ℂ) =
      ((∑ i : Bits n × E, (-1 : ℝ) ^ dotB a.1 i.1 * (-1 : ℝ) ^ dotB b.1 i.1 * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    intro a b
    have h : star x ⬝ᵥ ((P * (zOn a.1 * zOn b.1) * P) *ᵥ x) = star x ⬝ᵥ ((C a b • P) *ᵥ x) := by
      rw [hKLC a b]
    rw [smul_mulVec, dotProduct_smul, hyy, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      hstar, ← mulVec_mulVec, OD36_zOn_mulVec, OD36_zOn_mulVec] at h
    rw [← h]
    simp only [dotProduct, Pi.star_apply, hsgn]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.conj_mul', ← Complex.star_def]
    ring
  set s : (Kr n r → ℝ) → Bits n → ℝ := fun u y' => ∑ a, u a * (-1 : ℝ) ^ dotB a.1 y' with hs
  have hq : ∀ u : Kr n r → ℝ, (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)).re * nx =
      ∑ i : Bits n × E, s u i.1 ^ 2 * ‖y i‖ ^ 2 := by
    intro u
    rw [← Complex.re_mul_ofReal]
    have : (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)) * (nx : ℂ) =
        ((∑ i : Bits n × E, s u i.1 ^ 2 * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
      have e : ∀ a b, (u a : ℂ) * C a b * (u b : ℂ) * (nx : ℂ) = (u a : ℂ) * (u b : ℂ) * (C a b * nx) :=
        fun a b => by ring
      simp only [Finset.sum_mul, e, hK, hs]
      push_cast
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, Complex.ofReal_re]
  have hle : ∀ u : Kr n r → ℝ, ∑ a, u a * vchar r z a = 1 →
      px ≤ ∑ i : Bits n × E, s u i.1 ^ 2 * ‖y i‖ ^ 2 := by
    intro u hu
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · have : s u i.1 = 1 := by rw [h, ← hu]; simp [hs, vchar]
      rw [this]; simp
    · positivity
  have hpn : px ≤ nx := Finset.sum_le_sum fun i _ => by split_ifs <;> first | exact le_rfl | positivity
  have hgoal : px ≤ christoffel C z * nx := by
    rcases (show (0 : ℝ) ≤ nx by positivity).eq_or_lt with h0 | h0
    · rw [← h0] at hpn ⊢; simpa using hpn
    rw [← div_le_iff₀ h0]
    refine le_csInf ?_ ?_
    · have h0r : weight (fun _ : Fin n => false) ≤ r := by simp [weight]
      refine ⟨_, fun a => if a = ⟨fun _ => false, h0r⟩ then 1 else 0, ?_, rfl⟩
      simp [vchar, dotB]
    · rintro t ⟨u, hu, rfl⟩
      rw [div_le_iff₀ h0, hq]
      exact hle u hu
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hyy, ← mulVec_mulVec,
    ← mulVec_mulVec, hstar, OD36_piOn_mulVec]
  have hpi : star y ⬝ᵥ (fun i => if i.1 = z then y i else 0) = (px : ℂ) := by
    rw [hpx]; push_cast
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [Complex.conj_mul']
  rw [hpi, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (by linarith)
