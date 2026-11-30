-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.vEt_nonneg_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:24:33.24683+00:00
-- url     : https://prove2.me/submissions/3009d7e8-8db4-4bde-8a83-a711b8cf96ea

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Theorems.hex_77.hex_d7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_vEt_nonneg
import Theorems.hex_d1.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tied_et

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
theorem _root_.solution {large₂ : SizeData₂ D} {S : Scal B} {CRm : ℝ} {T : ℕ} {c Gc Prw Ch Ah Cf Af : ℝ}
    (hT : G.Tied large₂ S CRm T c Gc Prw Ch Ah Cf Af) (Q : LocalPointData G la) (hTie : Q.InTie S) (ζ : PtsG G la) :
    0 ≤ vEt Q ζ :=
  vEt_nonneg Q ζ (hTie ζ).2.2.1 (tied_et hT la)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
