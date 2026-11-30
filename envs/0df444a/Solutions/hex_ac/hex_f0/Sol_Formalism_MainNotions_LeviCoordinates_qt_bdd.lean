-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.qt_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:32.474346+00:00
-- url     : https://prove2.me/submissions/173371e0-d485-4794-8cb1-ede07fcedc47

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Theorems.hex_11.hex_ce.Thm_Formalism_MainNotions_LeviCoordinates_qt_basis_span
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open MeasureTheory NumberField Matrix Finset
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {N : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin N))) [DiscreteTopology L] [IsZLattice ℝ L]
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin N) => Metric.infDist x (L : Set _)) := by
  refine ⟨∑ i, ‖qt_basis L i‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hmem : ((ZSpan.floor (qt_basis L) x : Submodule.span ℤ (Set.range (qt_basis L))) : EuclideanSpace ℝ (Fin N)) ∈
      (L : Set _) := by
    exact (qt_basis_span L).le (ZSpan.floor (qt_basis L) x).2
  refine le_trans (Metric.infDist_le_dist_of_mem hmem) ?_
  rw [dist_eq_norm]
  exact ZSpan.norm_fract_le (qt_basis L) x
end Formalism.MainNotions.LeviCoordinates
