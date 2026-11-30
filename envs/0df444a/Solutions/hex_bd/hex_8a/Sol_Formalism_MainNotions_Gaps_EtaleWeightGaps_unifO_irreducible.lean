-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.unifO_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:04:59.827178+00:00
-- url     : https://prove2.me/submissions/e1bcb2ef-1fd6-48d7-9b3f-0baccdd9e31d

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Theorems.hex_0c.hex_44.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_unif_irreducible
import Theorems.hex_92.hex_a5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_irreducible_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) : Irreducible (unifO X la N) :=
  Op.irreducible_map X la N (unif_irreducible X la)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
