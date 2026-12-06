-- Prove2me | solution 1 for GlobalTheory.T.exists_siegelFamily_over_numberField
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:41:06.863256+00:00
-- url     : https://prove2.me/submissions/70bf98e0-8be9-454f-b464-d4075c2b2cc0

import Mathlib
import Definitions.hex_ff.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSiegelFamilyOverNumberField
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSiegelFamilyOverNumberFieldStatement
import Theorems.hex_8e.hex_9e.Thm_GlobalTheory_Moduli_cube_of_isLB
import Theorems.hex_84.hex_9c.Thm_GlobalTheory_SiegelFamilyNumberField_nonempty_baseChange
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_7c.hex_ca.Thm_GlobalTheory_ZM_CycBase_zF_prim
import Theorems.hex_2e.hex_e6.Thm_GlobalTheory_ZM_SiegelArithFamily_nonempty_sFam
import Theorems.hex_40.hex_f6.Thm_GlobalTheory_ZM_exists_arBase_away
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
namespace GlobalTheory.SiegelFamilyNumberField
open NumberField Polynomial
private theorem isPrimitiveRoot_map_localization_away (k : ℕ) (hk : 0 < k) (K : Type) [Field K]
    [NumberField K] (ζ : 𝓞 K) (hζ : IsPrimitiveRoot (algebraMap (𝓞 K) K ζ) k)
    (L : Type) [Field L] (β : Localization.Away (k : 𝓞 K) →+* L) :
    IsPrimitiveRoot (β (algebraMap (𝓞 K) (Localization.Away (k : 𝓞 K)) ζ)) k := by
  have hζO : IsPrimitiveRoot ζ k := hζ.of_map_of_injective (IsFractionRing.injective (𝓞 K) K)
  have hunit : IsUnit (β (algebraMap (𝓞 K) (Localization.Away (k : 𝓞 K)) (k : 𝓞 K))) :=
    (IsLocalization.Away.algebraMap_isUnit (k : 𝓞 K)).map β
  have hkL : ((k : ℕ) : L) ≠ 0 := by
    simpa using hunit.ne_zero
  haveI : NeZero ((k : ℕ) : L) := ⟨hkL⟩
  set g : 𝓞 K →+* L := β.comp (algebraMap (𝓞 K) (Localization.Away (k : 𝓞 K)))
  have hroot : IsRoot (cyclotomic k (𝓞 K)) ζ := hζO.isRoot_cyclotomic hk
  have : IsRoot (cyclotomic k L) (g ζ) := by
    rw [← map_cyclotomic k g, IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, hroot.eq_zero,
      map_zero]
  exact (isRoot_cyclotomic_iff).mp this
end GlobalTheory.SiegelFamilyNumberField
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
namespace GlobalTheory.SiegelFamilyNumberField
open NumberField Polynomial
theorem _root_.GlobalTheory.SiegelFamilyNumberField.exists_sFam_numberField : _root_.ReciprocityTheory.ChartRestriction.G.Out.Laws → _root_.ReciprocityTheory.ChartRestriction.G.Out.Laws2 → _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.ThetaUnifAV → ∀ h : ℕ, 1 ≤ h → ∃ (k : ℕ) (K : Type) (_ : Field K) (_ : NumberField K) (ζ : K) (σ : K →+* ℂ), 3 ≤ k ∧ Odd k ∧ σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) ∧ Nonempty (_root_.GlobalTheory.ZM.SFam h k ζ) := by
  intro hL hL2 hT h hh
  obtain ⟨j₀, hj₀⟩ := _root_.GlobalTheory.ZM.SiegelArithFamily.nonempty_sFam hL hL2
    _root_.GlobalTheory.Moduli.cube_of_isLB hT h 3 hh Nat.prime_three ⟨1, rfl⟩
  have hkpos : 0 < (3 ^ max j₀ 1) ^ 2 := by positivity
  haveI : NeZero ((3 ^ max j₀ 1) ^ 2) := ⟨hkpos.ne'⟩
  haveI := _root_.GlobalTheory.ZM.CycBase.cyc (k := (3 ^ max j₀ 1) ^ 2)
  haveI : NumberField ↥(_root_.GlobalTheory.ZM.CycBase.CF ((3 ^ max j₀ 1) ^ 2)) :=
    IsCyclotomicExtension.numberField {(3 ^ max j₀ 1) ^ 2} ℚ _
  have hprim : IsPrimitiveRoot (_root_.GlobalTheory.ZM.CycBase.zF ((3 ^ max j₀ 1) ^ 2)) ((3 ^ max j₀ 1) ^ 2) :=
    _root_.GlobalTheory.ZM.CycBase.zF_prim hkpos.ne'
  set k := (3 ^ max j₀ 1) ^ 2 with hk
  set K := ↥(_root_.GlobalTheory.ZM.CycBase.CF k) with hK
  let ζO : 𝓞 K := ⟨_root_.GlobalTheory.ZM.CycBase.zF k, hprim.isIntegral hkpos⟩
  have hζO : algebraMap (𝓞 K) K ζO = _root_.GlobalTheory.ZM.CycBase.zF k := rfl
  have hprimO : IsPrimitiveRoot ζO k :=
    (hζO ▸ hprim).of_map_of_injective (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨em, hem, -⟩ := _root_.GlobalTheory.ZM.exists_arBase_away
    (_root_.GlobalTheory.ZM.CycBase.CF k).val.toRingHom (n := k) hkpos.ne'
  let b : _root_.GlobalTheory.ZM.TBase (Localization.Away (k : 𝓞 K)) k :=
    ⟨((hprimO.isUnit hkpos.ne').map (algebraMap (𝓞 K) (Localization.Away (k : 𝓞 K)))).unit,
      by simpa using IsLocalization.Away.algebraMap_isUnit (k : 𝓞 K),
      fun L _ β => isPrimitiveRoot_map_localization_away k hkpos K ζO (hζO ▸ hprim) L β⟩
  have F0 := hj₀ (max j₀ 1) (le_max_left _ _) (Localization.Away (k : 𝓞 K)) b em hem
  have hunitK : IsUnit (algebraMap (𝓞 K) K (k : 𝓞 K)) := by
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hkpos.ne')
  let emb : Localization.Away (k : 𝓞 K) →+* K := IsLocalization.Away.lift (k : 𝓞 K) hunitK
  have hinjO : Function.Injective (algebraMap (𝓞 K) (Localization.Away (k : 𝓞 K))) :=
    IsLocalization.injective (Localization.Away (k : 𝓞 K))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.mpr hkpos.ne'))
  have hemb : Function.Injective emb := by
    refine (IsLocalization.lift_injective_iff _).mpr fun x y => ?_
    rw [hinjO.eq_iff, (IsFractionRing.injective (𝓞 K) K).eq_iff]
  obtain ⟨F1⟩ := _root_.GlobalTheory.SiegelFamilyNumberField.nonempty_baseChange F0.some emb hemb
  refine ⟨k, K, inferInstance, inferInstance, emb ↑b.ζ,
    (starRingEnd ℂ).comp (_root_.GlobalTheory.ZM.CycBase.CF k).val.toRingHom, ?_, ?_, ?_, ⟨F1⟩⟩
  · have h3 : 3 ≤ 3 ^ max j₀ 1 := Nat.le_self_pow (by omega) 3
    have h4 : 3 ^ max j₀ 1 ≤ (3 ^ max j₀ 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  · exact (Odd.pow ⟨1, rfl⟩).pow
  · have hb : emb ↑b.ζ = _root_.GlobalTheory.ZM.CycBase.zF k := by
      change emb (algebraMap (𝓞 K) (Localization.Away (k : 𝓞 K)) ζO) = _
      exact (IsLocalization.lift_eq _ _).trans hζO
    rw [RingHom.comp_apply, hb]
    change (starRingEnd ℂ) (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.zeta k) = _
    unfold _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.zeta
    rw [← Complex.exp_conj]
    congr 1
    simp [map_div₀, Complex.conj_ofReal, map_ofNat]
end GlobalTheory.SiegelFamilyNumberField
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
set_option maxHeartbeats 1000000
theorem solution : Out.Laws → Out.Laws2 → ThetaUnifAV → ∀ h : ℕ, 1 ≤ h → ∃ (k : ℕ) (K : Type) (_ : Field K) (_ : NumberField K) (ζ : K) (σ : K →+* ℂ), 3 ≤ k ∧ Odd k ∧ σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) ∧ Nonempty (SFam h k ζ) := by
  first | exact @GlobalTheory.SiegelFamilyNumberField.exists_sFam_numberField | exact GlobalTheory.SiegelFamilyNumberField.exists_sFam_numberField | (intros; apply GlobalTheory.SiegelFamilyNumberField.exists_sFam_numberField <;> assumption)
