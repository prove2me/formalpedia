-- Prove2me | solution 1 for SATotalCoeffLB.section_9_1_choice_of_s
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:35:59.786513+00:00
-- url     : https://prove2.me/submissions/c1560b3b-a2a7-4a77-a06f-e3546b196df3

import Mathlib
import Definitions.hex_b6.hex_08.Def_SATotalCoeffLB_QForm_eval
import Definitions.hex_b7.hex_a2.Def_SATotalCoeffLB_formOf
import Definitions.hex_74.hex_e8.Def_SATotalCoeffLB_signProd

open SATotalCoeffLB

namespace SolCS

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem z2_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide
theorem chi_add (a b : ZMod 2) : (-1 : ℝ) ^ ((a + b).val) = (-1) ^ a.val * (-1) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [z2_one_add_one, ZMod.val_one]
theorem chi_inj (a b : ZMod 2) (h : (-1 : ℝ) ^ a.val = (-1) ^ b.val) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [ZMod.val_one] at h ⊢ <;> norm_num at h
theorem chi_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ ((∑ i ∈ S, f i).val) = ∏ i ∈ S, (-1 : ℝ) ^ (f i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

/-- the linear functional `z ↦ a_z(xb)` -/
def lin {n : ℕ} (E : Finset (Pair n)) (xb : Fin n → ZMod 2) : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun z := ∑ e : E, z e * (xb e.1.1.1 * xb e.1.1.2)
  map_add' z z' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.mul_sum, mul_assoc]

theorem eval_eq {n : ℕ} (E : Finset (Pair n)) (xb : Fin n → ZMod 2) (z : E → ZMod 2) :
    (formOf E z).eval xb = lin E xb z := by
  classical
  unfold QForm.eval
  rw [← Finset.sum_subset (Finset.subset_univ E)]
  · rw [← Finset.sum_coe_sort E]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [formOf, dif_pos e.2, mul_assoc]
  · intro e _ he
    simp [formOf, dif_neg he]

end SolCS

open SolCS in
theorem solution (n : ℕ) (E : Finset (Pair n))
    (C : Submodule (ZMod 2) (E → ZMod 2)) (hd : n < Module.finrank (ZMod 2) C) :
    ∃ s : E → ℝ, (∀ e, s e = 1 ∨ s e = -1) ∧
      ¬ ∃ xb : Fin n → ZMod 2, ∀ z ∈ C,
        (-1 : ℝ) ^ ((formOf E z).eval xb).val = signProd s z := by
  classical
  set d := Module.finrank (ZMod 2) C
  let eqv : Module.Dual (ZMod 2) C ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
    (Module.finBasis (ZMod 2) C).dualBasis.equivFun
  let F : (Fin n → ZMod 2) → (Fin d → ZMod 2) := fun xb => eqv ((lin E xb).comp C.subtype)
  have hns : ¬ Function.Surjective F := by
    intro hs
    have := Fintype.card_le_of_surjective F hs
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact absurd (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2) |>.1 this) (not_le.2 hd)
  obtain ⟨w, hw⟩ : ∃ w, ∀ xb, F xb ≠ w := by
    by_contra h; push Not at h; exact hns h
  let φ : Module.Dual (ZMod 2) C := eqv.symm w
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
  refine ⟨fun e => (-1 : ℝ) ^ (ψ (Pi.single e 1)).val, fun e => ?_, ?_⟩
  · rcases zmod2_cases (ψ (Pi.single e 1)) with h | h <;> simp [h, ZMod.val_one]
  · rintro ⟨xb, hxb⟩
    apply hw xb
    have key : ∀ z ∈ C, lin E xb z = ψ z := by
      intro z hz
      have h := hxb z hz
      rw [eval_eq] at h
      apply chi_inj
      rw [h]
      unfold signProd
      have hz' : ψ z = ∑ e : E, z e * ψ (Pi.single e 1) := by
        conv_lhs => rw [show z = ∑ e : E, z e • Pi.single e (1 : ZMod 2) by
          ext i; simp [Finset.sum_apply, Pi.single_apply]]
        simp [map_sum, map_smul]
      rw [hz', chi_sum]
      refine Finset.prod_congr rfl (fun e _ => ?_)
      rcases zmod2_cases (z e) with h | h <;> simp [h]
    show eqv ((lin E xb).comp C.subtype) = w
    rw [← eqv.apply_symm_apply w]
    congr 1
    ext ⟨z, hz⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [key z hz]
    show ψ (C.subtype ⟨z, hz⟩) = φ ⟨z, hz⟩
    rw [← hψ]; rfl
