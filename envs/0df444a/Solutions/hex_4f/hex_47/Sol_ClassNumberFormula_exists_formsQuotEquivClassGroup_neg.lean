-- Prove2me | solution 1 for ClassNumberFormula.exists_formsQuotEquivClassGroup_neg
-- status  : ACCEPTED   (disprove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T19:33:25.331264+00:00
-- url     : https://prove2.me/submissions/4c4851e0-710e-4838-81f4-760732dd6f1e

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula.AuxU

open Polynomial ClassNumberFormula

instance fact12 : Fact (Irreducible (X ^ 2 - C ((-12 : ℤ) : ℚ))) := ⟨by
  have := X_pow_sub_C_irreducible_of_prime (K := ℚ) Nat.prime_two (a := ((-12 : ℤ) : ℚ))
    (fun b => by
      push_cast
      intro h
      nlinarith [sq_nonneg b])
  simpa using this⟩

abbrev K12 := AdjoinRoot (X ^ 2 - C ((-12 : ℤ) : ℚ))

theorem root_sq : (AdjoinRoot.root (X ^ 2 - C ((-12 : ℤ) : ℚ))) ^ 2 = (-12 : K12) := by
  have h := AdjoinRoot.mk_self (f := X ^ 2 - C ((-12 : ℤ) : ℚ))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  rw [sub_eq_zero.mp h]
  simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]

/-- `ℚ(√-12) = ℚ(√-3)` is the third cyclotomic field. -/
instance cyc : IsCyclotomicExtension {3} ℚ K12 := by
  set r : K12 := AdjoinRoot.root (X ^ 2 - C ((-12 : ℤ) : ℚ)) with hr
  have hr2 : r ^ 2 = -12 := root_sq
  set z : K12 := -1 / 2 + r / 4 with hz
  have hz2 : z ^ 2 = -1 - z := by
    rw [hz]
    linear_combination (1 / 16 : K12) * hr2
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz2
  have hprim : IsPrimitiveRoot z 3 := by
    refine IsPrimitiveRoot.mk_of_lt z (by norm_num) hz3 ?_
    intro l hl0 hl3 h
    interval_cases l
    · rw [pow_one] at h
      rw [h] at hz2
      norm_num at hz2
    · have h1 : z = -2 := by linear_combination hz2 - h
      rw [h1] at hz2
      norm_num at hz2
  rw [IsCyclotomicExtension.iff_singleton]
  refine ⟨⟨z, hprim⟩, fun x => ?_⟩
  have hzmem : z ∈ Algebra.adjoin ℚ {b : K12 | b ^ 3 = 1} := Algebra.subset_adjoin hz3
  have hrmem : r ∈ Algebra.adjoin ℚ {b : K12 | b ^ 3 = 1} := by
    have h1 : r = 4 * z + 2 := by
      rw [hz]
      ring
    rw [h1]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (ofNat_mem _ 4) hzmem) (ofNat_mem _ 2)
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.aeval_eq p, Polynomial.aeval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hrmem i) _

theorem subsingleton_classGroup : Subsingleton (ClassGroup (𝓞 K12)) := by
  have : IsPrincipalIdealRing (𝓞 K12) := IsCyclotomicExtension.Rat.three_pid K12
  have h := card_classGroup_eq_one (R := 𝓞 K12)
  exact (@Fintype.card_le_one_iff_subsingleton _ instFintypeClassGroupOfIsPrincipalIdealRing).mp h.le

/-- All coefficients of the form are even. -/
def Even3 (f : BinaryQuadForm) : Prop := 2 ∣ f.a ∧ 2 ∣ f.b ∧ 2 ∣ f.c

theorem even3_iff_of_equiv (f g : BinaryQuadForm) (h : BinaryQuadForm.ProperlyEquivalent f g) :
    Even3 f ↔ Even3 g := by
  obtain ⟨γ, rfl⟩ := h
  set p : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with hp
  set q : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hq
  set r : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 with hr
  set s : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 with hs
  have hdet : p * s - q * r = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  have hga : (f.comp γ).a = f.a * p ^ 2 + f.b * p * r + f.c * r ^ 2 := rfl
  have hgb : (f.comp γ).b = 2 * f.a * p * q + f.b * (p * s + q * r) + 2 * f.c * r * s := rfl
  have hgc : (f.comp γ).c = f.a * q ^ 2 + f.b * q * s + f.c * s ^ 2 := rfl
  have ea : f.a = (f.comp γ).a * s ^ 2 - (f.comp γ).b * r * s + (f.comp γ).c * r ^ 2 := by
    rw [hga, hgb, hgc]
    linear_combination (-(f.a) * (p * s - q * r + 1)) * hdet
  have eb : f.b = -2 * (f.comp γ).a * s * q + (f.comp γ).b * (s * p + q * r)
      - 2 * (f.comp γ).c * r * p := by
    rw [hga, hgb, hgc]
    linear_combination (-(f.b) * (p * s - q * r + 1)) * hdet
  have ec : f.c = (f.comp γ).a * q ^ 2 - (f.comp γ).b * q * p + (f.comp γ).c * p ^ 2 := by
    rw [hga, hgb, hgc]
    linear_combination (-(f.c) * (p * s - q * r + 1)) * hdet
  unfold Even3
  have key : ∀ x : ℤ, (2 : ℤ) ∣ x ↔ ((x : ZMod 2) = 0) := fun x => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  simp only [key]
  constructor
  · rintro ⟨ha, hb, hc⟩
    rw [hga, hgb, hgc]
    push_cast
    simp [ha, hb, hc]
  · rintro ⟨ha, hb, hc⟩
    rw [ea, eb, ec]
    push_cast
    simp [ha, hb, hc]

end ClassNumberFormula.AuxU

open ClassNumberFormula ClassNumberFormula.AuxU in
theorem solution : ¬ (∀ (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hm : quadDisc m < 0),
    Nonempty (Quot (fun f g : FormsOfDisc (quadDisc m) =>
      BinaryQuadForm.ProperlyEquivalent f.1 g.1) ≃
        ClassGroup (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))) := by
  intro H
  have hq48 : quadDisc (-12) = -48 := by
    unfold quadDisc
    norm_num
  have hm : quadDisc (-12) < 0 := by rw [hq48]; norm_num
  obtain ⟨e⟩ := H (-12) hm
  have hsub : Subsingleton (ClassGroup (𝓞 K12)) := subsingleton_classGroup
  let F : FormsOfDisc (quadDisc (-12)) :=
    ⟨⟨1, 0, 12⟩, by rw [hq48]; simp [BinaryQuadForm.disc], fun _ => by norm_num⟩
  let G : FormsOfDisc (quadDisc (-12)) :=
    ⟨⟨2, 0, 6⟩, by rw [hq48]; simp [BinaryQuadForm.disc], fun _ => by norm_num⟩
  have heq : Quot.mk (fun f g : FormsOfDisc (quadDisc (-12)) =>
      BinaryQuadForm.ProperlyEquivalent f.1 g.1) F = Quot.mk _ G :=
    e.injective (Subsingleton.elim _ _)
  let P : Quot (fun f g : FormsOfDisc (quadDisc (-12)) =>
      BinaryQuadForm.ProperlyEquivalent f.1 g.1) → Prop :=
    Quot.lift (fun f => Even3 f.1) (fun f g h => propext (even3_iff_of_equiv f.1 g.1 h))
  have hP : P (Quot.mk _ F) = P (Quot.mk _ G) := by rw [heq]
  have hG : Even3 G.1 := ⟨⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩⟩
  have hF : ¬ Even3 F.1 := by
    rintro ⟨h, -, -⟩
    have h1 : (2 : ℤ) ∣ 1 := h
    norm_num at h1
  exact hF (hP.mpr hG)
