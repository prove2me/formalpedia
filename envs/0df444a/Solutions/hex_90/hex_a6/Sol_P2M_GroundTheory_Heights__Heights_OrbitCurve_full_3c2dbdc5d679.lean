-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_OrbitCurve_full_3c2dbdc5d679
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:32:17.044652+00:00
-- url     : https://prove2.me/submissions/37a7ce6c-ed48-41e5-a1de-694231997ea0

import Mathlib
import Definitions.hex_a2.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightOrbitCurve
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Theorems.hex_17.hex_be.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_isPrime_orbitIdeal_50bb33dec3b8
import Theorems.hex_a7.hex_18.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_isMultiHomogIdeal_orbitIdeal_5ad0b5ef0050
import Theorems.hex_37.hex_36.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_isRelevant_orbitIdeal_7694845330c2
import Theorems.hex_63.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_isHorizontal_orbitIdeal_fbfadf85b618
import Theorems.hex_46.hex_35.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_ringKrullDim_orbitIdeal_cc019d8891ab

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G Algebra
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace OrbitCurve
theorem _root_.solution : OrbitCurve.Statement := by
  intro ι _ _ _ n x hx
  exact ⟨inferInstance, ⟨OrbitCurve.isPrime_orbitIdeal x, OrbitCurve.isMultiHomogIdeal_orbitIdeal x,
    OrbitCurve.isRelevant_orbitIdeal hx⟩, OrbitCurve.isHorizontal_orbitIdeal x,
    OrbitCurve.ringKrullDim_orbitIdeal hx⟩
end OrbitCurve
end GroundTheory.Heights₂.Heights
