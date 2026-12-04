-- Prove2me | solution 1 for GlobalTheory.LargeSplitPrime.exists_degree_one_avoiding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:29:00.40326+00:00
-- url     : https://prove2.me/submissions/78a2215f-7c7f-4ee6-a43c-618a9e2f3714

import Mathlib
import Definitions.hex_c4.hex_2e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SArith
import Definitions.hex_4b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsGoodSplitPrimeCmField
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_11.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDegreeOneAvoiding
import Theorems.hex_5d.hex_ac.Thm_GlobalTheory_SW_SplitPrime_exists_degree_one
import Theorems.hex_07.hex_34.Thm_GlobalTheory_SW_SplitPrime_exists_prim_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory GlobalTheory.LargeSplitPrime
namespace GlobalTheory.LargeSplitPrime
theorem _root_.solution (N : Type) [Field N] [NumberField N] (m : ℤ) (hm : m ≠ 0) :
    ∃ P : Ideal (𝓞 N), P.IsMaximal ∧ (m : 𝓞 N) ∉ P ∧ Function.Surjective (Int.castRingHom (𝓞 N ⧸ P)) := by
  obtain ⟨θ, d, hd, -, hden⟩ := GlobalTheory.SW.SplitPrime.exists_prim_den N
  by_cases hθ : θ = 0
  · refine GlobalTheory.SW.SplitPrime.exists_degree_one (1 : 𝓞 N) one_ne_zero d hd (fun a => ?_) m hm
    obtain ⟨g, hg⟩ := hden a
    refine ⟨C (g.coeff 0), ?_⟩
    rw [hg, hθ, aeval_C, aeval_def, eval₂_at_zero]
  · exact GlobalTheory.SW.SplitPrime.exists_degree_one θ hθ d hd hden m hm
end GlobalTheory.LargeSplitPrime
