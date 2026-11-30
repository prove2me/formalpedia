-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.sum_comp_le_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:28:22.212801+00:00
-- url     : https://prove2.me/submissions/e67d458f-2f43-49a4-9204-d378f56ab4af

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal
import Theorems.hex_24.hex_4e.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_padicValNat_factorial_le_real
import Theorems.hex_09.hex_7e.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_sum_padicValInt_le_factorial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
open Polynomial
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (A : Finset ℤ) (f : ℤ → ℤ)
    (hf : Set.InjOn f A) (n : ℕ) (hA : ∀ j ∈ A, 1 ≤ f j ∧ f j ≤ n) :
    ((∑ j ∈ A, padicValInt ℓ (f j) : ℕ) : ℝ) ≤ (n : ℝ) / ((ℓ : ℝ) - 1) := by
  have h := Finset.sum_image (f := padicValInt ℓ) hf
  rw [← h]
  refine le_trans (Nat.cast_le.mpr (sum_padicValInt_le_factorial ℓ _ n ?_))
    (padicValNat_factorial_le_real ℓ n)
  intro t ht
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
  exact hA j hj
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
