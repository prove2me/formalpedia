-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_core_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:43:54.28743+00:00
-- url     : https://prove2.me/submissions/ea234881-dbdc-4fd2-9adf-1b464b7d9f7f

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {n' : ℕ} (TT : Finset (Fin n')) (r : ℕ) (de h x : ℝ) (h3 : 3 * goodG' r de h x ≤ n') :
    (orbitSmallMultiplicity r h x + 1) * ((6 * r + 1) * goodU de) ≤ n' ∧
      (orbitSmallMultiplicity r h x + 5) * ((6 * r + 1) * goodU de) ≤ goodG' r de h x ∧
      TT.map Fin.valEmbedding ⊆ Finset.range n' := by
  refine ⟨?_, le_refl _, ?_⟩
  · have : (orbitSmallMultiplicity r h x + 1) * ((6 * r + 1) * goodU de) ≤ goodG' r de h x := by
      unfold goodG' goodEll
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_range.mpr b.isLt
end Formalism.MainNotions.G.WittFrameLocaliserOrders
