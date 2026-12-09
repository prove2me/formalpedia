-- Prove2me | solution 1 for HKOT23.FiniteSampler.unitary_global_phase_balanced_moments
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:09.712796+00:00
-- url     : https://prove2.me/submissions/ef5c5bd2-f6ee-4ab0-96b2-edee506d0aef

import Mathlib
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction

set_option autoImplicit false
set_option linter.all false

open Matrix HKOT23
open scoped ComplexConjugate

theorem solution (d : ℕ) (hd : 0 < d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ V : Matrix.specialUnitaryGroup (Fin d) ℂ, ∀ k,
      tpeMomentMatrix (k:=k) V.val = tpeMomentMatrix (k:=k) U.val := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (U.val.det⁻¹) hd
  have hdU : ‖U.val.det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.property)
  have hzPow : ‖z‖^d = 1 := by rw [← norm_pow,hz,norm_inv,hdU,inv_one]
  have hzNorm : ‖z‖ = 1 := by
    rcases lt_trichotomy ‖z‖ 1 with h|h|h
    · have H := pow_lt_pow_left₀ h (norm_nonneg z) (Nat.ne_of_gt hd)
      rw [hzPow,one_pow] at H
      exact False.elim (lt_irrefl _ H)
    · exact h
    · have H := pow_lt_pow_left₀ h zero_le_one (Nat.ne_of_gt hd)
      rw [hzPow,one_pow] at H
      exact False.elim (lt_irrefl _ H)
  have hunit : z*star z = 1 := by
    change z * conj z = 1
    calc
      _ = (Complex.normSq z:ℂ) := Complex.mul_conj _
      _ = _ := by simp [Complex.normSq_eq_norm_sq,hzNorm]
  have hu : U.val*U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have VU : z • U.val ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (z • U.val)*(z • U.val)ᴴ = 1
    have H : (z • U.val)ᴴ = star z • U.valᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,star_mul,mul_comm]
    rw [H,smul_mul_assoc,mul_smul_comm,smul_smul,hunit,one_smul,hu]
  have Vdet : (z • U.val).det = 1 := by
    rw [Matrix.det_smul,Fintype.card_fin,hz]
    apply inv_mul_cancel₀
    intro H
    rw [H,norm_zero] at hdU
    norm_num at hdU
  let V : Matrix.specialUnitaryGroup (Fin d) ℂ :=
    ⟨z • U.val,Matrix.mem_specialUnitaryGroup_iff.mpr ⟨VU,Vdet⟩⟩
  refine ⟨V,fun k => ?_⟩
  have E (a b : ℂ) : z*a*star (z*b) = a*star b := by
    rw [star_mul]
    calc
      _ = (z*star z)*(a*star b) := by ring
      _ = _ := by rw [hunit,one_mul]
  ext i j
  simp only [tpeMomentMatrix,Matrix.of_apply,V,Matrix.smul_apply,smul_eq_mul,E]
