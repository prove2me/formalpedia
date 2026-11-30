-- Prove2me | solution 1 for Formalism.CohomologicalDescent.DepthNonnegative.block_ideal_bound_derived
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:29.198997+00:00
-- url     : https://prove2.me/submissions/b8bfd5e5-9ec9-4873-9377-45c46c06c9ed

import Definitions.hex_59.hex_24.Def_Formalism_PieriBlockIdeals_BlockIdealBound5Derived
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_12.hex_59.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_UnitNormBounds
import Definitions.hex_fd.hex_12.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_JointCorollaryFiveBound
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_8c.hex_58.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDbasisLemmas
import Definitions.hex_a6.hex_ee.Def_Formalism_RankGapBounds_RankGapProofs_FormsTensorLocalization
import Definitions.hex_66.hex_97.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RegularCuspidalTrace
import Definitions.hex_59.hex_cd.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DepthNonnegative
import Theorems.hex_bf.hex_49.Thm_Formalism_CohomologicalDescent_DepthNonnegative_block_ideal_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.DepthNonnegative
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds
open Formalism.RankGapBounds.ChebyshevFactorialBounds
namespace Formalism.CohomologicalDescent.DepthNonnegative
theorem _root_.solution : BlockIdealBound5Derived := by
  intro hD ι _ _ D hP h l hl hE hlJ h2 h3 h4
  obtain ⟨O, _, _, _, A, _, _, G, _, Γ, K, jK, lam, _, _, T, _, _, _, _, S, ϖ, n₀, e, Λ, L, _, _, _, _, _,
    hwt, hT, hB, hJ⟩ := h l hl hE hlJ h2 h3 h4
  exact block_ideal_at hD ι D l O A G Γ K jK lam T S ϖ n₀ e Λ L hwt hP hT hB hJ
end Formalism.CohomologicalDescent.DepthNonnegative
