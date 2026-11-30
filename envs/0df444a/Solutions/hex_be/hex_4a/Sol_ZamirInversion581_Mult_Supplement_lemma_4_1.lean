-- Prove2me | solution 1 for ZamirInversion581.Mult.Supplement.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:16:43.963812+00:00
-- url     : https://prove2.me/submissions/ab7ca77b-e356-4c5e-83b3-4c2fc60a7bdf

import Mathlib
import Definitions.hex_0a.hex_e9.Def_ZamirInversion581_Mult_Supplement_Statistics

set_option autoImplicit false

open ZamirInversion581.Mult.Supplement

namespace F41aux

lemma unif_bind_equiv {α β : Type*} [Fintype α] [Nonempty α] (e : α ≃ α) (f : α → PMF β) :
    (PMF.uniformOfFintype α).bind f = (PMF.uniformOfFintype α).bind (f ∘ e) := by
  ext b
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Function.comp]
  exact (e.tsum_eq (fun a => (Fintype.card α : ENNReal)⁻¹ * f a b)).symm

lemma part1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (D : Mat F n → PMF F)
    (A : Mat F n) (d : Fˣ) (hd : A.det = d) :
    maskedLaw D A = shift d (normalized D) := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (hd ▸ d.isUnit)
  have hAg : ((hu.unit : GL (Fin n) F) : Mat F n) = A := hu.unit_spec
  unfold shift normalized maskedLaw
  conv_rhs => rw [unif_bind_equiv (Equiv.mulRight hu.unit)]
  rw [PMF.map_bind]
  congr 1
  funext R
  simp only [Function.comp, Equiv.coe_mulRight, Units.val_mul, hAg, PMF.map_comp]
  congr 1
  funext z
  have hd0 : (d : F) ≠ 0 := d.ne_zero
  simp only [Function.comp, Matrix.det_mul, hd]
  field_simp

lemma exists_T {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (A : Mat F n)
    (hA : A.det = 0) (c : Fˣ) :
    ∃ T : GL (Fin n) F, (T : Mat F n) * A = A ∧ (T : Mat F n).det = c := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hA
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv0 (funext h)
  set w : Fin n → F := Pi.single i (((c : F) - 1) / v i) with hw
  set M : Matrix (Fin n) (Fin n) F :=
    1 + Matrix.replicateCol (Fin 1) w * Matrix.replicateRow (Fin 1) v with hM
  have hdet : M.det = c := by
    have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) w v
    rw [hM]
    refine h1.trans ?_
    rw [hw, dotProduct_single]
    field_simp
    ring
  have hMA : M * A = A := by
    have h1 : M * A = A + Matrix.vecMulVec w (Matrix.vecMul v A) := by
      have h2 := Matrix.vecMulVec_mul w v A
      have h3 := Matrix.vecMulVec_eq (Fin 1) w v
      rw [hM, add_mul, one_mul, ← h2, h3]
      rfl
    rw [h1, hv]
    simp
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (hdet ▸ c.isUnit)
  exact ⟨hu.unit, by rw [hu.unit_spec]; exact hMA, by rw [hu.unit_spec]; exact hdet⟩

lemma invariant {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (D : Mat F n → PMF F)
    (A : Mat F n) (hA : A.det = 0) (c : Fˣ) :
    maskedLaw D A = (maskedLaw D A).map (fun x => x / (c : F)) := by
  obtain ⟨T, hTA, hTd⟩ := exists_T n A hA c
  unfold maskedLaw
  conv_lhs => rw [unif_bind_equiv (Equiv.mulRight T)]
  rw [PMF.map_bind]
  congr 1
  funext R
  simp only [Function.comp, Equiv.coe_mulRight, Units.val_mul, PMF.map_comp, Matrix.mul_assoc,
    hTA]
  congr 1
  funext z
  simp only [Function.comp, Matrix.det_mul, hTd, div_div]

lemma map_apply_inj {β : Type*} (p : PMF β) (g : β → β) (hg : Function.Injective g) (a : β) :
    (p.map g) (g a) = p a := by
  rw [PMF.map_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    have : g a ≠ g b := fun h => hb (hg h).symm
    simp [this]

lemma part2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (D : Mat F n → PMF F)
    (A : Mat F n) (hA : A.det = 0) (z : Fˣ) :
    mass (maskedLaw D A) (z : F) ≤ 1 / (Fintype.card F - 1 : ℝ) := by
  set P := maskedLaw D A with hP
  have key : ∀ y : F, ∀ c : Fˣ, P y = P (y * c) := by
    intro y c
    have h := invariant n D A hA c
    rw [← hP] at h
    have hg : Function.Injective (fun x : F => x / (c : F)) := by
      intro a b hab
      simpa [div_left_inj' c.ne_zero] using hab
    calc P y = (P.map (fun x => x / (c : F))) y := by rw [← h]
      _ = (P.map (fun x => x / (c : F))) ((fun x => x / (c : F)) (y * c)) := by
          simp [c.ne_zero]
      _ = P (y * c) := map_apply_inj P _ hg _
  have hall : ∀ u : Fˣ, P (u : F) = P (z : F) := by
    intro u
    rw [key (u : F) (u⁻¹ * z)]
    congr 1
    simp
  have hsum : (Fintype.card Fˣ : ENNReal) * P (z : F) ≤ 1 := by
    calc (Fintype.card Fˣ : ENNReal) * P (z : F) = ∑ u : Fˣ, P (u : F) := by
          simp [hall]
      _ = ∑ x ∈ (Finset.univ : Finset Fˣ).map ⟨Units.val, Units.val_injective⟩, P x := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ x : F, P x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 1 := by rw [← PMF.tsum_coe P, tsum_fintype]
  have hne : P (z : F) ≠ ⊤ := PMF.apply_ne_top P _
  have hreal : (Fintype.card Fˣ : ℝ) * mass P (z : F) ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
    exact this
  have hcard : (Fintype.card Fˣ : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Fintype.card_units]
    have : 1 ≤ Fintype.card F := Fintype.card_pos
    push_cast [this]
    ring
  have h2 : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.one_lt_card
  rw [hcard] at hreal
  rw [le_div_iff₀ (by linarith)]
  linarith

end F41aux

theorem solution (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (D : Mat F n → PMF F) (A : Mat F n) :
    (∀ d : Fˣ, A.det = (d : F) → maskedLaw D A = shift d (normalized D)) ∧
    (A.det = 0 → ∀ z : Fˣ,
      mass (maskedLaw D A) (z : F) ≤ 1 / (Fintype.card F - 1 : ℝ)) :=
  ⟨fun d hd => F41aux.part1 n D A d hd, fun hA z => F41aux.part2 n D A hA z⟩
