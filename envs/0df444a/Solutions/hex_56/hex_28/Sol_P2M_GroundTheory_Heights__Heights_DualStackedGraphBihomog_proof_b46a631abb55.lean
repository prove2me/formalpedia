-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedGraphBihomog_proof_b46a631abb55
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:33:16.31082+00:00
-- url     : https://prove2.me/submissions/260437a4-3d5a-4e47-8fd5-c3e7b2297547

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
import Theorems.hex_c4.hex_00.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_sum_bipart_b0403ddbeed4
import Theorems.hex_ff.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_isMultiHomog_bipart_070ef8a13190
import Theorems.hex_31.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_stackedFormEval_bipart_11027d95a42c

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open StackedGraphBihomogeneous
namespace GroundTheory.Heights₂.Heights
namespace DualStackedGraphBihomog
theorem _root_.solution : DualStackedGraphBihomog.Statement := by
  intro K _ _ i F F' T _ _ b b' a hb f hf
  exact ⟨f.support.image bideg, bipart f, sum_bipart f,
    fun p _ => ⟨isMultiHomog_bipart f p, stackedFormEval_bipart b b' hb hf p⟩⟩
end DualStackedGraphBihomog
end GroundTheory.Heights₂.Heights
