-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.isLat_inW_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:16:05.494564+00:00
-- url     : https://prove2.me/submissions/89ecdf38-9000-41a5-8928-4fa085a48fa2

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_a6.hex_ea.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_inW_loc_fg
import Theorems.hex_21.hex_a8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_span_inW_loc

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (ka : WeightFamilies.Wt D j)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (N : Submodule (𝓞 B.KO) X.Forms) (hN : N ≤ X.Msup ka) (hfg : N.FG)
    (hW : X.locK la (X.Msup ka) ≤ X.locK la N) :
    Formalism.LatticeIndexTer.IsLat (X.Ol la) (X.Kl la) ↥(T0.WL X ka la) (T0.inW X ka la (X.loc la N)) := by
  exact ⟨inW_loc_fg X la ka N hN hfg, span_inW_loc X la ka N hN hW⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
