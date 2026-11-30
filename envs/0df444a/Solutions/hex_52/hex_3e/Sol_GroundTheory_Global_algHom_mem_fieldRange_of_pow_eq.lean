-- Prove2me | solution 1 for GroundTheory.Global.algHom_mem_fieldRange_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:45.601131+00:00
-- url     : https://prove2.me/submissions/d8e8ff61-1edc-4725-ae9f-9413ae7cfe47

import Mathlib
import Definitions.hex_94.hex_58.Def_GroundTheory_GlobalFields_SecondInequality_Statement
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Definitions.hex_9e.hex_dc.Def_GroundTheory_GlobalFields_SecondInequality_PowFinrankMemRangeInfiniteLocalNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Module IntermediateField
open GroundTheory.ProfCoh IdeleGroup IdeleNorm SemiLocal
open scoped TensorProduct NumberField.LiesOver
variable {K : Type*} [Field K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
namespace GroundTheory.Global
theorem _root_.solution {L F E : Type*} [Field L] [Field F] [Field E]
    [Algebra K L] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    {a : K} {α : L} (hα : α ^ n = algebraMap K L a) (hgen : K⟮α⟯ = ⊤) (ι : L →ₐ[K] E)
    {x : F} (hx : x ^ n = algebraMap K F a) (m : L) :
    ι m ∈ (algebraMap F E).fieldRange := by
  have hαr : ι α ∈ (algebraMap F E).fieldRange := by
    by_cases hx0 : x = 0
    · have ha : a = 0 := by
        rw [hx0, zero_pow (NeZero.ne n)] at hx
        exact (algebraMap K F).injective (by rw [← hx, map_zero])
      rw [ha, map_zero, pow_eq_zero_iff (NeZero.ne n)] at hα
      rw [hα, map_zero]
      exact zero_mem _
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
    have hζ' : IsPrimitiveRoot (algebraMap K E ζ) n :=
      hζ.map_of_injective (algebraMap K E).injective
    have hx0' : algebraMap F E x ≠ 0 := (map_ne_zero _).2 hx0
    have hpow : ι α ^ n = algebraMap F E x ^ n := by
      rw [← map_pow, hα, ι.commutes, ← map_pow, hx, ← IsScalarTower.algebraMap_apply]
    have hroot : (ι α / algebraMap F E x) ^ n = 1 := by
      rw [div_pow, hpow, div_self (pow_ne_zero _ hx0')]
    obtain ⟨k, -, hk⟩ := hζ'.eq_pow_of_pow_eq_one hroot
    refine ⟨algebraMap K F ζ ^ k * x, ?_⟩
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, hk, div_mul_cancel₀ _ hx0']
  let J : IntermediateField K E := Subfield.toIntermediateField (algebraMap F E).fieldRange
    fun c ↦ ⟨algebraMap K F c, (IsScalarTower.algebraMap_apply K F E c).symm⟩
  have hle : K⟮α⟯ ≤ J.comap ι := adjoin_simple_le_iff.2 hαr
  rw [hgen] at hle
  exact hle (Set.mem_univ m)
end GroundTheory.Global
