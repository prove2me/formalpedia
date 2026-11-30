-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LocalOrder_proof_97612c660f69
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T05:04:37.56603+00:00
-- url     : https://prove2.me/submissions/08026d9e-bd4b-486f-abc8-7eca8b3401b5

import Mathlib
import Definitions.hex_41.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLength
import Definitions.hex_19.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranches
import Definitions.hex_a3.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveBranchLength
import Definitions.hex_28.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLocalOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Matrix ComplexSets
namespace GroundTheory.Heights₂.Heights
namespace LocalOrder
theorem _root_.solution (hL : SliceLength.Statement) (hS : SliceBranches.Statement)
    (hC : CurveBranchLength.Statement) : LocalOrder.Statement := by
  intro n d J W u p m γ ord hJ hdim hu hW hp hcov hsl hdisj hord
  obtain ⟨U, hUo, hUd, hU⟩ := hL n d J W u hJ hdim hu hW
  obtain ⟨q, _, L, ⟨hrad, hlen⟩, c, hccov, hcdisj, hcord⟩ :=
    hS n d J W u p m γ ord hJ hdim hu hW hp hcov hsl hdisj hord U
      (fun q => {L | IsRadicalAt (sliceIdeal J L q) q ∧
        localMult (J ⊔ Ideal.span {linForm u}) W =
          localMult (sliceIdeal J L q ⊔ Ideal.span {linForm u}) (RingHom.ker (eval q))})
      hUo hUd hU
  rw [hlen]
  exact hC n (sliceIdeal J L q) u q m c ord hrad hccov hcdisj hcord
end LocalOrder
end GroundTheory.Heights₂.Heights
