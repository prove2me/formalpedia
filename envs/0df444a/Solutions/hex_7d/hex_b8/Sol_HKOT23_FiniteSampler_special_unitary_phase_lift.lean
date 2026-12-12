-- Prove2me | solution 1 for HKOT23.FiniteSampler.special_unitary_phase_lift
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:30:12.162377+00:00
-- url     : https://prove2.me/submissions/15a9c715-6fbc-4278-bdb2-25cf64ccb714

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix
open scoped ComplexConjugate

theorem solution {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (U : Matrix.unitaryGroup I ℂ) :
    ∃ (z : ℂ) (V : Matrix.specialUnitaryGroup I ℂ), z*star z=1 ∧ V.val=z • U.val := by
  let d := Fintype.card I
  have hd : 0 < d := Fintype.card_pos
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
  have VU : z • U.val ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (z • U.val)*(z • U.val)ᴴ = 1
    have H : (z • U.val)ᴴ = star z • U.valᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,star_mul,mul_comm]
    rw [H,smul_mul_assoc,mul_smul_comm,smul_smul,hunit,one_smul,hu]
  have Vdet : (z • U.val).det = 1 := by
    rw [Matrix.det_smul,hz]
    apply inv_mul_cancel₀
    intro H
    rw [H,norm_zero] at hdU
    norm_num at hdU
  let V : Matrix.specialUnitaryGroup I ℂ :=
    ⟨z • U.val,Matrix.mem_specialUnitaryGroup_iff.mpr ⟨VU,Vdet⟩⟩
  exact ⟨z,V,hunit,rfl⟩
