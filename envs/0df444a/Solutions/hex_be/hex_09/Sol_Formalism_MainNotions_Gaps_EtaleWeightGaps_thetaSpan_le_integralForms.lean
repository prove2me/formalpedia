-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.thetaSpan_le_integralForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:55:56.923623+00:00
-- url     : https://prove2.me/submissions/61eda8c3-1c23-442d-9ccd-d56af3151055

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO)) (S : Scal B)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hΘ : X.Theta S (addL wF wL T) wL wF T ≤ X.Msup (addL wF wL T)) :
    Th1 X la G.N (addL wF wL T) S wL wF T ≤ M1 X la G.N (addL wF wL T) :=
  Submodule.span_mono (Set.image_mono (Submodule.comap_mono (Submodule.span_mono (Set.image_mono hΘ))))
end Formalism.MainNotions.Gaps.EtaleWeightGaps
