-- Prove2me | solution 1 for GlobalTheory.OrderEval.exists_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:51.417407+00:00
-- url     : https://prove2.me/submissions/8053256d-4ec8-4279-b8fa-6025f93d069b

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSubDvdChoosePrimePowOfLtStatement
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffAevalOneAddXPowSubOneNeZeroStatement
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotDvdCoeffAevalOneAddXPowSubOneStatement
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationPolynomialAtRootOfUnitySubOneStatement
import Definitions.hex_94.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLowCoeffNotDvdOfCongrMulStatement
import Definitions.hex_25.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExponentStrictlyLeastWeightStatement
import Definitions.hex_f3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitFamilyOfFiniteCoefficientsStatement
import Definitions.hex_81.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDetermina
import Theorems.hex_94.hex_ee.Thm_GlobalTheory_OrderEval_addVal_le_iff_not_dvd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_00.hex_c5.Thm_GlobalTheory_T_valuation_polynomial_at_root_of_unity_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.OrderEval
namespace GlobalTheory.OrderEval
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ) (l : ℕ) (hl : l.Prime) (h0 : (l : O) ≠ 0) (hu : ¬ IsUnit (l : O))
    (J : Type) [Finite J] (v : J → ℕ) (W : ℕ) :
    ∃ N : ℕ, ∀ h : J → Polynomial O, (∀ y, ∃ w ≤ W, ¬ ϖ ^ (v y + 1) ∣ (h y).coeff w) →
      ∃ BB : Finset ℕ, BB.card ≤ N ∧ ∀ k, 1 ≤ k → k ∉ BB →
        ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
          [IsLocalHom (algebraMap O O')], Function.Injective (algebraMap O O') →
          ∀ ζ : O', IsPrimitiveRoot ζ (l ^ k) → ∀ y, Polynomial.aeval (ζ - 1) (h y) ≠ 0 ∧
            Formalism.MainNotions.BlochKatoReduction.Gen.nval O' l (Polynomial.aeval (ζ - 1) (h y)) ≤
              (v y : ℝ) / ((IsDiscreteValuationRing.addVal O (l : O)).toNat : ℝ)
                + W / (Nat.totient (l ^ k) : ℝ) := by
  classical
  haveI := Fintype.ofFinite J
  refine ⟨∑ y, (W + v y), fun h hh => ?_⟩
  choose w hw hd using hh
  have hne : ∀ y, (h y).coeff (w y) ≠ 0 := fun y h1 => hd y (by rw [h1]; exact dvd_zero _)
  have hval : ∀ y, (IsDiscreteValuationRing.addVal O ((h y).coeff (w y))).toNat ≤ v y :=
    fun y => ENat.toNat_le_of_le_coe ((addVal_le_iff_not_dvd hϖ _ _).2 (hd y))
  choose BB c hc hB using fun y => GlobalTheory.T.valuation_polynomial_at_root_of_unity_sub_one O l hl h0 hu (h y) (w y) (hne y)
  refine ⟨Finset.univ.biUnion BB, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _ =>
    (hc y).trans (Nat.add_le_add (hw y) (hval y))), ?_⟩
  intro k hk hkB O' _ _ _ _ _ hinj ζ hζ y
  obtain ⟨h1, h2⟩ := hB y k hk (fun h3 => hkB (Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _, h3⟩))
  obtain ⟨h3, h4⟩ := h2 O' hinj ζ hζ
  refine ⟨h3, h4 ▸ h1.trans (add_le_add ?_ ?_)⟩
  · unfold Formalism.MainNotions.BlochKatoReduction.Gen.nval
    exact div_le_div_of_nonneg_right (by exact_mod_cast hval y) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hw y) (Nat.cast_nonneg _)
end GlobalTheory.OrderEval
