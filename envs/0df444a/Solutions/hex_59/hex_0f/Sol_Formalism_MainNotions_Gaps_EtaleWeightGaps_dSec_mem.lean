-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.dSec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:37:38.194417+00:00
-- url     : https://prove2.me/submissions/97889720-2350-4eca-b24c-8d7cab3cd544

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
import Theorems.hex_24.hex_cb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdLw_mem
import Theorems.hex_b0.hex_da.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_dSec_apply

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
attribute [local instance] LwAlgKl
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (l : Fin (WeightFamilies.dimY D j)) (u : WeightFamilies.Wt D j) (a : ℕ) (x : Lw X la w) (hx : x ∈ JHfr X la w u (a + 1)) :
    dSec X la w l x ∈ JHfr X la w u a := by
  rw [dSec_apply]
  exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (pdLw_mem X la w _ u a hx)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
