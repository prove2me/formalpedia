-- Prove2me | solution 2 for GlobalTheory.T.exists_scale_fractionalIdeal_integral_avoid_maximals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:13.568167+00:00
-- url     : https://prove2.me/submissions/12f04dea-a1e8-42e2-819a-b934c7970697

import Mathlib
import Definitions.hex_d6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleFractionalIdealIntegralAvoidMaximals
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_76.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleFractionalIdealIntegralAvoidMaximalsStatement
import Theorems.hex_ad.hex_9a.Thm_GlobalTheory_exists_scale_integral_not_le_maximal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (I : Submodule (𝓞 E) E), I.FG → I ≠ ⊥ →
    ∀ (ι : Type) [Fintype ι] (Q : ι → Ideal (𝓞 E)), (∀ i, (Q i).IsMaximal) →
    ∃ s : E, s ≠ 0 ∧ (∀ a ∈ I, IsIntegral ℤ (s * a)) ∧ ∀ i, ∃ a ∈ I, ∃ o : 𝓞 E, (o : E) = s * a ∧ o ∉ Q i := by
  first | exact @GlobalTheory.exists_scale_integral_not_le_maximal | exact GlobalTheory.exists_scale_integral_not_le_maximal | (intros; apply GlobalTheory.exists_scale_integral_not_le_maximal <;> assumption)
end _root_.GlobalTheory.T
