-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.hasNegativeNormalizedForm_of_twelve_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:19:25.612893+00:00
-- url     : https://prove2.me/submissions/b876721a-65d1-4cb6-8bad-bd4c03b9031d

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
import Theorems.hex_a6.hex_1b.Thm_Section4_RealForms_NormalizedRealModularForm_coeff_zero
import Theorems.hex_17.hex_00.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffContinuous_apply
import Theorems.hex_c8.hex_b5.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffLinear_apply
import Theorems.hex_26.hex_13.Thm_Section4_RealForms_RealCuspForm_Coordinates_ofForm_toForm
import Theorems.hex_7f.hex_74.Thm_Section4_RealForms_RealCuspForm_Coordinates_toForm_ofForm
import Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
import Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
import Theorems.hex_9b.hex_59.Thm_Section4_RealForms_RealCuspForm_coeff_zero
import Theorems.hex_c0.hex_62.Thm_Section4_RealForms_RealCuspForm_exists_coeff_neg
import Theorems.hex_75.hex_54.Thm_Section4_RealForms_RealCuspForm_ext
attribute [local simp] Section4.FiniteHalfspace.mem_finiteIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_fullIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_halfspace
attribute [local simp] Section4.RealForms.EisensteinDecomposition.coordinates_to_cuspPart
attribute [local simp] Section4.RealForms.EisensteinDecomposition.cuspPart_toRealModularForm
attribute [local simp] Section4.RealForms.NormalizedRealModularForm.coeff_zero
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffLinear_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.ofForm_toForm
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.toForm_ofForm
attribute [local simp] Section4.RealForms.RealCuspForm.coe_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_zero


section
open Set
open scoped MatrixGroups UpperHalfPlane
namespace Section4.RealForms
open UpperHalfPlane
namespace NonnegativityBound
private theorem realDiscriminant_ne_zero : realDiscriminant ≠ 0 := by
  intro hzero
  have hcusp : CuspForm.discriminant = 0 := congrArg Subtype.val hzero
  have hvalue := congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ f I) hcusp
  exact ModularForm.discriminant_ne_zero I (by simpa using hvalue)
private theorem exists_nonzero_realCusp_of_twelve_le (k : ℕ) (hk4 : k % 4 = 0)
    (hk12 : 12 ≤ k) : ∃ g : RealCuspForm (k : ℤ), g ≠ 0 := by
  by_cases hk : k = 12
  · subst k
    exact ⟨realDiscriminant, realDiscriminant_ne_zero⟩
  · have hkgt : 12 < k := by omega
    have hjpos : 0 < k - 12 := Nat.sub_pos_of_lt hkgt
    have hj4 : (k - 12) % 4 = 0 := by omega
    let e := EisensteinDecomposition.eisenstein (k - 12) hjpos hj4
    let g0 := realCuspMul realDiscriminant e
    have hweight : (12 : ℤ) + (k - 12 : ℕ) = (k : ℤ) := by omega
    let g : RealCuspForm (k : ℤ) := realCuspMcast hweight g0
    refine ⟨g, ?_⟩
    have hDeltaModular :
        CuspForm.toModularFormₗ (realDiscriminant : CuspForm 𝒮ℒ 12) ≠ 0 := by
      exact fun h ↦ realDiscriminant_ne_zero
        (Subtype.ext (CuspForm.toModularFormₗ_injective h))
    have hE : e.1 ≠ 0 := by
      exact EisensteinSeries.E_ne_zero
        (AdmissibleWeight.three_le hjpos hj4) (AdmissibleWeight.even hj4)
    have hproduct :
        (CuspForm.toModularFormₗ (realDiscriminant : CuspForm 𝒮ℒ 12)).mul e.1 ≠ 0 :=
      ModularForm.mul_ne_zero ⟨1, one_mem_strictPeriods_SL, one_pos⟩ hDeltaModular hE
    intro hg
    apply hproduct
    have hcusp : g0.1 = 0 := by
      have hmcast : (realCuspMcast hweight g0).1 = 0 := by
        simpa [g] using congrArg Subtype.val hg
      ext z
      have hvalue := congrArg (fun f : CuspForm 𝒮ℒ (k : ℤ) ↦ f z) hmcast
      change g0.1 z = 0 at hvalue
      exact hvalue
    have hmodular := congrArg CuspForm.toModularFormₗ hcusp
    calc
      (CuspForm.toModularFormₗ (realDiscriminant : CuspForm 𝒮ℒ 12)).mul e.1 =
          CuspForm.toModularFormₗ
            ((realDiscriminant : CuspForm 𝒮ℒ 12).mulModularForm e.1) := by
            ext z
            rfl
      _ = 0 := by simpa [g0, realCuspMul] using hmodular
end NonnegativityBound
end Section4.RealForms
end

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hk12 : 12 ≤ k) : HasNegativeNormalizedForm k := by
  obtain ⟨g, hg⟩ := exists_nonzero_realCusp_of_twelve_le k hk4 hk12
  have hkzpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hkpos
  obtain ⟨n, hnpos, hnneg⟩ := RealCuspForm.exists_coeff_neg hkzpos g hg
  let en : ℝ := EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n
  let bn : ℝ := RealCuspForm.coeff g n
  let t : ℝ := (en + 1) / (-bn)
  let F : NormalizedRealModularForm (k : ℤ) := by
    refine ⟨EisensteinDecomposition.eisenstein k hkpos hk4 +
      t • RealCuspForm.toRealModularForm g, ?_⟩
    change RealModularForm.coeffLinear 0
      (EisensteinDecomposition.eisenstein k hkpos hk4 +
        t • RealCuspForm.toRealModularForm g) = 1
    rw [map_add, map_smul]
    change RealModularForm.coeff (EisensteinDecomposition.eisenstein k hkpos hk4) 0 +
      t * RealModularForm.coeff (RealCuspForm.toRealModularForm g) 0 = 1
    rw [EisensteinDecomposition.eisenstein_coeff_zero,
      RealCuspForm.coeff_toRealModularForm, RealCuspForm.coeff_zero]
    ring
  refine ⟨F, n, ?_⟩
  change RealModularForm.coeff
    (EisensteinDecomposition.eisenstein k hkpos hk4 +
      t • RealCuspForm.toRealModularForm g) n < 0
  change RealModularForm.coeffLinear n
    (EisensteinDecomposition.eisenstein k hkpos hk4 +
      t • RealCuspForm.toRealModularForm g) < 0
  rw [map_add, map_smul]
  change en + t * bn < 0
  have hbn : bn < 0 := hnneg
  have hcancel : (-bn)⁻¹ * bn = -1 := by
    rw [inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt hbn)]
  have hscale : en + t * bn = -1 := by
    dsimp [t]
    rw [div_eq_mul_inv]
    calc
      en + (en + 1) * (-bn)⁻¹ * bn =
          en + (en + 1) * ((-bn)⁻¹ * bn) := by ring
      _ = -1 := by rw [hcancel]; ring
  rw [hscale]
  norm_num
end Section4.RealForms.NonnegativityBound
