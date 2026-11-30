-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Ext.all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T13:07:41.963571+00:00
-- url     : https://prove2.me/submissions/b086b8cc-1d4e-4d42-a549-e87cf2f75b04

import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_9f.hex_e4.Def_Formalism_FilteredPoleLength_LocalDescentLevels_IntegralMulExpNegSq
import Definitions.hex_96.hex_17.Def_Formalism_FilteredPoleLength_LocalDescentLevels_ExistsSumOfMemSpanImage
import Definitions.hex_d3.hex_74.Def_Formalism_FilteredPoleLength_LocalDescentLevels_MinimumChainBounds
import Definitions.hex_9c.hex_32.Def_Formalism_FilteredPoleLength_LocalDescentLevels_DetMulEqSumPrincipal
import Definitions.hex_99.hex_b1.Def_Formalism_FilteredPoleLength_LocalDescentLevels_GAdjugateNormBound
import Definitions.hex_54.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ExtProof
import Theorems.hex_7d.hex_28.Thm_Formalism_LatticeBaseChangeAlt_ballVolume
import Theorems.hex_63.hex_e4.Thm_Formalism_LatticeBaseChangeAlt_cauchyBinetMax
import Theorems.hex_7d.hex_cb.Thm_Formalism_LatticeBaseChangeAlt_detPerturbNumeric
import Theorems.hex_d9.hex_60.Thm_Formalism_LatticeBaseChangeAlt_detPerturbation
import Theorems.hex_67.hex_2a.Thm_Formalism_LatticeBaseChangeAlt_detProductRest
import Theorems.hex_2e.hex_02.Thm_Formalism_LatticeBaseChangeAlt_gHadamard
import Theorems.hex_3b.hex_b5.Thm_Formalism_LatticeBaseChangeAlt_gaussian_tail_bound
import Theorems.hex_a9.hex_1f.Thm_Formalism_LatticeBaseChangeAlt_nearestPlane
import Theorems.hex_5b.hex_05.Thm_Formalism_LatticeBaseChangeAlt_packingCount


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.Ext
namespace ReciprocityTheory.ChartRestriction.G.I2.Ext
theorem _root_.solution : All :=
  ⟨Formalism.LatticeBaseChangeAlt.packingCount, Formalism.LatticeBaseChangeAlt.gaussian_tail_bound, Formalism.LatticeBaseChangeAlt.ballVolume, Formalism.LatticeBaseChangeAlt.gHadamard,
    Formalism.LatticeBaseChangeAlt.nearestPlane, Formalism.LatticeBaseChangeAlt.cauchyBinetMax, Formalism.LatticeBaseChangeAlt.detPerturbation,
    Formalism.LatticeBaseChangeAlt.detPerturbNumeric, Formalism.LatticeBaseChangeAlt.detProductRest⟩
end ReciprocityTheory.ChartRestriction.G.I2.Ext
