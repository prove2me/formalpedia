-- Prove2me | solution 1 for GlobalTheory.CondTieChoice.normVal_sub_one_le_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:13:39.386487+00:00
-- url     : https://prove2.me/submissions/9e71ba7f-f19b-48c9-a351-3b2288d181fc

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.CondTieChoice
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
namespace GlobalTheory.CondTieChoice
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (l : ℕ) (u : Oˣ)
    (m : ℤ) (hm : u ^ m ≠ 1) :
    Formalism.MainNotions.BlochKatoReduction.Gen.nval O l ((u : O) - 1) ≤ Formalism.MainNotions.BlochKatoReduction.Gen.nval O l (((u ^ m : Oˣ) : O) - 1) := by
  have hdvd : ((u : O) - 1) ∣ (((u ^ m : Oˣ) : O) - 1) := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, ← geom_sum_mul]
      exact Dvd.intro_left _ rfl
    · refine ⟨-((u ^ n)⁻¹ : Oˣ) * ∑ i ∈ Finset.range n, (u : O) ^ i, ?_⟩
      have h1 : (((u ^ (-(n : ℤ)) : Oˣ) : O) - 1) = -(((u ^ n)⁻¹ : Oˣ) : O) * (((u ^ n : Oˣ) : O) - 1) := by
        rw [zpow_neg, zpow_natCast, mul_sub, neg_mul, Units.inv_mul, mul_one]
        ring
      rw [h1, Units.val_pow_eq_pow_val, ← geom_sum_mul]
      ring
  have hne : (((u ^ m : Oˣ) : O) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hm (Units.ext (by rw [h, Units.val_one]))
  have hle := (IsDiscreteValuationRing.addVal_le_iff_dvd).2 hdvd
  have hfin : IsDiscreteValuationRing.addVal O (((u ^ m : Oˣ) : O) - 1) ≠ ⊤ := by
    rw [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]
    exact hne
  unfold Formalism.MainNotions.BlochKatoReduction.Gen.nval
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast ENat.toNat_le_toNat hle hfin
end GlobalTheory.CondTieChoice
