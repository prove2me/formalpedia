-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:03:48.002872+00:00
-- url     : https://prove2.me/submissions/8d03ce7a-d1f9-4e7a-bb0e-d93cd52b667a

import Mathlib
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_1b.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogTwoXc
import Definitions.hex_af.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_MultAtHorizontalEqZero
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_31.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_R1_of_first_5beb06046114


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter
namespace R1
theorem _root_.solution (h0 : ArithVarZeroStatement) (hFF : FibreFiniteStatement)
    (hPF : RegularityProductFormula.Statement) : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.R1.Statement :=
  GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.R1.of_first ⟨RegularityIndependence.proof h0 hFF hPF, RegularityAdditive.proof h0 hFF⟩
end R1
end GroundTheory.Heights₂.Heights.Inter
