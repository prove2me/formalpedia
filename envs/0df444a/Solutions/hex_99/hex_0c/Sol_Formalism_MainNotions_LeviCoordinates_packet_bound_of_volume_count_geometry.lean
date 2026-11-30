-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.packet_bound_of_volume_count_geometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:21:58.42295+00:00
-- url     : https://prove2.me/submissions/3e037d13-5678-4aae-a699-b14ce7a61407

import Definitions.hex_56.hex_b4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfTriangleInequality
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
import Definitions.hex_cc.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionStatementOfEnd
import Definitions.hex_7b.hex_09.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FormalDegreeOfSchurOrth
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Definitions.hex_44.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelGeometryConditionsOfVolumeCount
import Theorems.hex_e0.hex_d9.Thm_Formalism_MainNotions_LeviCoordinates_kernel_geometry_conditions_of_volume_count
import Theorems.hex_a2.hex_44.Thm_Formalism_MainNotions_LeviCoordinates_theorem_count_of_geometry
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution : ∃ c' cb : ℝ, 0 < c' ∧ 0 < cb ∧ ∀ Cd Cq Cv Cres A Cb cε : ℝ, 1 ≤ Cd → 0 ≤ Cq → 16 * Cq ≤ Cd → 1 ≤ Cv →
    1 ≤ A → 0 < cε → cε ≤ 1 / 90000 →
    ∃ (n₁ : ℕ) (C₂ : ℝ), ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (C : ℝ), n₁ ≤ n₀ → C₂ ≤ C → adm2 D → adm7 D Cres → DiscreteSeriesDecayBound D →
      LocalProjectorRealPlace D → Conclusion2 D n₀ A Cb → DistTri → VolumeCountGeometryConditions n₀ A C cb cε Cv Cd Cq → PointsLemma D n₀ A C c' cb := by
  obtain ⟨c', cb, hc', hcb, h⟩ := theorem_count_of_geometry
  obtain ⟨C₃, h3⟩ := kernel_geometry_conditions_of_volume_count
  refine ⟨c', cb, hc', hcb, fun Cd Cq Cv Cres A Cb cε hCd hCq hCC hCv hA hcε hcε2 => ?_⟩
  obtain ⟨n₁, C₂, h⟩ := h Cd Cq Cv Cres A Cb cε hCd hCq hCC hCv hA hcε hcε2
  refine ⟨max n₁ 1, max C₂ C₃, fun D n₀ C hn hC h2 h7 hdec hloc hb htri hS => ?_⟩
  exact h D n₀ C (le_trans (le_max_left _ _) hn) (le_trans (le_max_left _ _) hC) h2 h7 hdec hb
    (h3 D n₀ A C cb cε Cv Cd Cq (le_trans (le_max_right _ _) hn) (le_trans (le_max_right _ _) hC) h2 hdec hloc htri hS)
end Formalism.MainNotions.LeviCoordinates
