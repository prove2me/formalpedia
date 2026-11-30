-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.closedSubgroups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:15:23.237998+00:00
-- url     : https://prove2.me/submissions/ddf69c83-042d-4996-a864-b4abc9186a6b

import Definitions.hex_84.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ClosedSubgroupsStatement
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_20.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_Groups
import Theorems.hex_62.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_groups_sset_closed
import Theorems.hex_2e.hex_b4.Thm_Formalism_FourierDecayAlt_P_B2x2_closedG
import Theorems.hex_1d.hex_38.Thm_Formalism_FourierDecayAlt_P_B2x2_closedN
import Theorems.hex_ca.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x3_closedW
import Theorems.hex_36.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x3_compactW
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_e5.hex_85.Thm_Formalism_QuantumDeterminants_sGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : ClosedSubgroupsStatement := by
  intro k r z
  refine ⟨Formalism.FourierDecayAlt.P.B2x2.closedG k r, Formalism.FourierDecayAlt.P.B2x2.closedN k r, fun hz hT => ⟨Formalism.FourierDecayAlt.P.B2x3.closedW k r z, ?_⟩⟩
  obtain ⟨h1, hmul, hinv⟩ := Formalism.QuantumDeterminants.sGroup k r z hz
  refine ⟨h1, hmul, hinv, ?_, groups_sset_closed k r z (Formalism.FourierDecayAlt.P.B2x3.compactW k r z hz hT)⟩
  rintro s ⟨h, hh, m, hm, rfl⟩
  rw [Matrix.det_mul]
  exact ((Formalism.FourierDecayAlt.P.B2x3.closedW k r z).unit h hh).mul ((Formalism.FourierDecayAlt.P.B2x2.closedN k r).unit m hm)
end ReciprocityTheory.ChartRestriction.DS.Lap
