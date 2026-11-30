-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.rq_eq_zero_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:33:23.462026+00:00
-- url     : https://prove2.me/submissions/aaf49c8a-fc45-4069-acf1-caa0af5d21c3

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Theorems.hex_05.hex_ff.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rho_eq_zero_of_ge
import Theorems.hex_17.hex_e7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoP_eq_zero_of_rho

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
theorem _root_.solution {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData X ka wL wF) (hj : D.R.m ≤ j)
    {large₂ : SizeData₂ D} {S : Scal B} {CRm : ℝ} {T : ℕ} {c Gc Prw Ch Ah Cf Af : ℝ}
    (hT : G.Tied large₂ S CRm T c Gc Prw Ch Ah Cf Af) : G.rq = 0 := by
  rw [hT.2.2.2.2.2.2.2.2.2.1]
  exact rhoP_eq_zero_of_rho (rho_eq_zero_of_ge hj) CRm T c ka
end Formalism.MainNotions.Gaps.EtaleWeightGaps
