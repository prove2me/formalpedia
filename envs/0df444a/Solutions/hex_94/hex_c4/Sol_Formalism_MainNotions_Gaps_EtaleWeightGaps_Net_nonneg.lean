-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Net_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:48:39.388388+00:00
-- url     : https://prove2.me/submissions/e2f43cfd-5932-4e27-8efc-43f9fd8ac240

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF}
    {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
    (h : ∀ y : X.Pt la, ((2 * G.iet * X.phiC la y : ℝ) : EReal) ≤ X.vAt la y (X.inc _ G.et)) : 0 ≤ Q.Net := by
  unfold LocalPointData.Net
  refine finsum_nonneg fun ζ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  refine EReal.toReal_nonneg (le_trans ?_ (h (Q.y ζ)))
  have h0 : (0 : ℝ) ≤ 2 * G.iet * X.phiC la (Q.y ζ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Formalism.MainNotions.Gaps.T0.phiC_nonneg X la (Q.y ζ))
  exact_mod_cast h0
end Formalism.MainNotions.Gaps.EtaleWeightGaps
