-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.vEt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:51:55.149139+00:00
-- url     : https://prove2.me/submissions/a0eb635a-61a4-429b-b7c7-ff29559b310c

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Theorems.hex_04.hex_0e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_phiC_le_vEt
import Theorems.hex_5c.hex_d8.Thm_Formalism_MainNotions_Gaps_T0_phiC_nonneg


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
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (Q : LocalPointData G la) (ζ : PtsG G la)
    (hfin : j < D.R.m → X.vAt la (Q.y ζ) (X.inc _ G.et) ≠ ⊤)
    (hEt : j < D.R.m → 0 < G.iet ∧
      ∀ y : X.Pt la, ((2 * G.iet * X.phiC la y : ℝ) : EReal) ≤ X.vAt la y (X.inc _ G.et)) :
    0 ≤ vEt Q ζ :=
  (Formalism.MainNotions.Gaps.T0.phiC_nonneg X la (Q.y ζ)).trans (phiC_le_vEt Q ζ hfin hEt)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
