-- Prove2me | solution 1 for GlobalTheory.CyclotomicCompletion.exists_complete_dvr_primitiveRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:00:14.767309+00:00
-- url     : https://prove2.me/submissions/5bd0a23b-7b05-4328-9a64-5f17ed8bbcfb

import Mathlib
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_a9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompleteDvrPrimitiveRoot
import Theorems.hex_8b.hex_f5.Thm_GlobalTheory_CyclotomicCompletion_exists_place_above
import Theorems.hex_1b.hex_72.Thm_GlobalTheory_NormIntegers_isAdicComplete_of_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open GlobalTheory GlobalTheory.CyclotomicCompletion
namespace GlobalTheory.CyclotomicCompletion
theorem _root_.solution : ∀ l : ℕ, l.Prime → ∃ (O : Type) (_ : CommRing O)
    (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
    (_ : IsAdicComplete (IsLocalRing.maximalIdeal O) O) (_ : CharZero O),
    ¬ IsUnit (l : O) ∧ ∃ ζ : O, IsPrimitiveRoot ζ l := by
  intro l hl
  have : NeZero l := ⟨hl.ne_zero⟩
  let K : Type := CyclotomicField l ℚ
  obtain ⟨v, hv⟩ := exists_place_above K hl
  have hinj : Function.Injective (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hc : IsAdicComplete (maximalIdeal (v.adicCompletionIntegers K))
      (v.adicCompletionIntegers K) := by
    refine NormIntegers.isAdicComplete_of_fg (C := v.adicCompletion K) ⟨?_, ?_, ?_⟩
      (IsNoetherian.noetherian _) (maximalIdeal.isMaximal _).ne_top
    · exact FaithfulSMul.algebraMap_injective _ _
    · intro x
      have : ‖(x : v.adicCompletion K)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 x.2
      exact_mod_cast this
    · intro x hx
      have : ‖x‖ ≤ 1 := by exact_mod_cast hx
      exact ⟨⟨x, Valued.toNormedField.norm_le_one_iff.1 this⟩, rfl⟩
  refine ⟨v.adicCompletionIntegers K, inferInstance, inferInstance, inferInstance, hc,
    charZero_of_injective_algebraMap hinj, ?_, ?_⟩
  · rw [← map_natCast (algebraMap (𝓞 K) (v.adicCompletionIntegers K)),
      adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply,
      valuedAdicCompletion_eq_valuation', valuation_eq_one_iff_notMem]
    exact fun h => h hv
  · have : IsCyclotomicExtension {l} ℚ K := CyclotomicField.isCyclotomicExtension l ℚ
    have hζ := IsCyclotomicExtension.zeta_spec l ℚ K
    exact ⟨_, hζ.toInteger_isPrimitiveRoot.map_of_injective hinj⟩
end GlobalTheory.CyclotomicCompletion
