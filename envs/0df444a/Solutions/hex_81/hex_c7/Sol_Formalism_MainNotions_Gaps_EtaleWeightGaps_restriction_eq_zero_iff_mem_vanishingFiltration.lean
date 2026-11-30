-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.restriction_eq_zero_iff_mem_vanishingFiltration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:27.80161+00:00
-- url     : https://prove2.me/submissions/140e430a-1c6f-43ea-bb96-996c46566cf8

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_1e.hex_d9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoW_eq_zero_iff
import Theorems.hex_b2.hex_84.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_WKoneEquiv_rhoW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (u : WeightFamilies.Wt D j) (f : ↥(Vw X la N u)) :
    rho0 X la w u f = 0 ↔ (f : Rp X la N) ∈ Fil X la w u 1 := by
  rw [← rhoW_eq_zero_iff, ← WKoneEquiv_rhoW, LinearEquiv.map_eq_zero_iff]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
