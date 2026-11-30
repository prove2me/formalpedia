-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.lenAt_Qm_eq_zero_of_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:34:29.664807+00:00
-- url     : https://prove2.me/submissions/cb5ab5fa-ec6f-4197-8d6e-8a7ed14a9d77

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Theorems.hex_ca.hex_d8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Qm_subsingleton_of_rho
import Theorems.hex_66.hex_0f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_lenAt_eq_zero_of_subsingleton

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {j : ℕ} (hρ : WeightFamilies.rho D j = 0) (CR T c : ℝ) (ka : WeightFamilies.Wt D j)
    (la : HeightOneSpectrum (𝓞 B.KO)) (N : Submodule (𝓞 B.KO) (WeightFamilies.Qm B CR T c j ka)) :
    WeightFamilies.lenAt B la (WeightFamilies.Qm B CR T c j ka ⧸ N) = 0 := by
  have := Qm_subsingleton_of_rho (B := B) hρ CR T c ka
  exact lenAt_eq_zero_of_subsingleton la _
end Formalism.MainNotions.Gaps.EtaleWeightGaps
