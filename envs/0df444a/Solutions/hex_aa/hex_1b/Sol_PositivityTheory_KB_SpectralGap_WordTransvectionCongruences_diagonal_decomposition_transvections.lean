-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.diagonal_decomposition_transvections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:49:11.372548+00:00
-- url     : https://prove2.me/submissions/162f4b43-1f6c-460c-a1f1-11869df37d3c

import Mathlib
import Definitions.hex_ad.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
open Matrix
namespace PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
theorem _root_.solution {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] {i j : ι} (hij : i ≠ j)
    {a : F} (ha : a ≠ 0) :
    SpecialLinearGroup.diag2n hij a ha = SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij.symm (-a⁻¹) * SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij (-1) * SpecialLinearGroup.transvection hij.symm 1 *
      SpecialLinearGroup.transvection hij (-1) := by
  apply SpecialLinearGroup.coeMonoidHom_injective
  simp only [map_mul, SpecialLinearGroup.coeMonoidHom_apply, SpecialLinearGroup.diag2n_coe, SpecialLinearGroup.transvection_coe, mul_add, add_mul,
    one_mul, mul_one, single_mul_single_same]
  simp only [single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hij,
    zero_add, add_zero, single_mul_single_same, zero_mul, mul_zero]
  ext x y
  by_cases hxi : i = x
  · subst x
    by_cases hyi : i = y
    · subst y; (simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, diagonal_apply, hij, hij.symm, ha, *]
        <;> (try field_simp) <;> (try ring) <;> (try (split_ifs <;> simp_all)))
    by_cases hyj : j = y
    · subst y; (simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, diagonal_apply, hij, hij.symm, ha, *]
        <;> (try field_simp) <;> (try ring) <;> (try (split_ifs <;> simp_all)))
    (simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, diagonal_apply, hij, hij.symm, ha, *]
        <;> (try field_simp) <;> (try ring) <;> (try (split_ifs <;> simp_all)))
  by_cases hxj : j = x
  · subst x
    by_cases hyi : i = y
    · subst y; (simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, diagonal_apply, hij, hij.symm, ha, *]
        <;> (try field_simp) <;> (try ring) <;> (try (split_ifs <;> simp_all)))
    by_cases hyj : j = y
    · subst y; (simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, diagonal_apply, hij, hij.symm, ha, *]
        <;> (try field_simp) <;> (try ring) <;> (try (split_ifs <;> simp_all)))
    (simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, diagonal_apply, hij, hij.symm, ha, *]
        <;> (try field_simp) <;> (try ring) <;> (try (split_ifs <;> simp_all)))
  by_cases hyi : i = y
  · subst y; (simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, diagonal_apply, hij, hij.symm, ha, *]
        <;> (try field_simp) <;> (try ring) <;> (try (split_ifs <;> simp_all)))
  by_cases hyj : j = y
  · subst y; (simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, diagonal_apply, hij, hij.symm, ha, *]
        <;> (try field_simp) <;> (try ring) <;> (try (split_ifs <;> simp_all)))
  (simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, diagonal_apply, hij, hij.symm, ha, *]
        <;> (try field_simp) <;> (try ring) <;> (try (split_ifs <;> simp_all)))
end PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
