-- Prove2me | solution 1 for MeloHernandez2026.ex_Z7C3_selfadjoint
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:38:25.13396+00:00
-- url     : https://prove2.me/submissions/a0b29178-2736-45eb-92ca-ea1399b32ada

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

open MonoidAlgebra MeloHernandez2026

abbrev G3 := Multiplicative (ZMod 3)

theorem p3_forall_G3 (P : G3 → Prop) (h0 : P 1) (h1 : P gC3) (h2 : P (gC3 * gC3)) : ∀ h, P h := by
  intro h
  have : ∀ k : ZMod 3, P (Multiplicative.ofAdd k) := by
    intro k; fin_cases k
    · exact h0
    · exact h1
    · exact h2
  exact this h.toAdd

theorem p3_e1 : gC3 ≠ 1 := by decide
theorem p3_e2 : gC3 * gC3 ≠ 1 := by decide
theorem p3_e3 : gC3 * gC3 ≠ gC3 := by decide
theorem p3_e4 : gC3 * (gC3 * gC3) = 1 := by decide
theorem p3_e5 : gC3 * gC3 * gC3 = 1 := by decide
theorem p3_e6 : gC3⁻¹ = gC3 * gC3 := by decide
theorem p3_e7 : (gC3 * gC3)⁻¹ = gC3 := by decide
theorem p3_e8 : gC3 * gC3 * (gC3 * gC3) = gC3 := by decide
theorem p3_e9 : gC3 * gC3 * gC3 * gC3 = gC3 := by decide

theorem p3_c3_coeff (a b c : ZMod 7) (h : G3) :
    (c3 a b c).coeff h = if h = 1 then a else if h = gC3 then b else c := by
  revert h
  apply p3_forall_G3 <;> simp [c3, coeff_add, coeff_single, Finsupp.single_apply, p3_e1, p3_e2,
    p3_e3, p3_e1.symm, p3_e2.symm, p3_e3.symm]

theorem p3_c3_eta (x : MonoidAlgebra (ZMod 7) G3) :
    x = c3 (x.coeff 1) (x.coeff gC3) (x.coeff (gC3 * gC3)) := by
  ext h; revert h
  apply p3_forall_G3 <;> simp [p3_c3_coeff, p3_e1, p3_e2, p3_e3]

theorem p3_c3_inj (a b c a' b' c' : ZMod 7) :
    c3 a b c = c3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h1 := congrArg (fun y => y.coeff 1) h
    have h2 := congrArg (fun y => y.coeff gC3) h
    have h3 := congrArg (fun y => y.coeff (gC3 * gC3)) h
    simp [p3_c3_coeff, p3_e1, p3_e2, p3_e3] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem p3_c3_mul (a b c a' b' c' : ZMod 7) :
    c3 a b c * c3 a' b' c' =
      c3 (a * a' + b * c' + c * b') (a * b' + b * a' + c * c') (a * c' + c * a' + b * b') := by
  rw [p3_c3_eta (c3 a b c * c3 a' b' c'), p3_c3_inj]
  simp only [c3, mul_add, add_mul, single_mul_single, coeff_add, coeff_single,
    Finsupp.single_apply, mul_one, one_mul, ← mul_assoc, p3_e9, p3_e5]
  simp [p3_e1, p3_e2, p3_e3, p3_e1.symm, p3_e2.symm, p3_e3.symm, mul_assoc, p3_e4]

  refine ⟨by ring, by ring, by ring⟩

theorem p3_c3_star (a b c : ZMod 7) : gStar (c3 a b c) = c3 a c b := by
  ext h
  have : (gStar (c3 a b c)).coeff h = (c3 a b c).coeff h⁻¹ := by
    simp [gStar, Finsupp.equivMapDomain_apply]
  rw [this]; revert h
  apply p3_forall_G3 <;> simp [p3_c3_coeff, p3_e1, p3_e2, p3_e3, p3_e6, p3_e7, p3_e8]

theorem solution :
    {x : MonoidAlgebra (ZMod 7) (Multiplicative (ZMod 3)) | x * x = x ∧ gStar x = x} =
      {c3 0 0 0, c3 1 0 0, c3 3 2 2, c3 5 5 5} := by
  ext x
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = c3 a b c := ⟨_, _, _, p3_c3_eta x⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, p3_c3_mul,
    p3_c3_star, p3_c3_inj]
  revert a b c
  decide +kernel
