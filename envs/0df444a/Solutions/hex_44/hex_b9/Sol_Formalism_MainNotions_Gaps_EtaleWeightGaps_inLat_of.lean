-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.inLat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:25:51.448258+00:00
-- url     : https://prove2.me/submissions/d6fa5e97-3cc4-421b-8ef8-24ea1e8b73c6

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isLat_inW_loc
import Theorems.hex_06.hex_13.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Msup_fg
import Theorems.hex_76.hex_bb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_locK_le_of_span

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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ) (la : HeightOneSpectrum (𝓞 B.KO))
    (hM : Submodule.IsLattice B.KO (B.Mlat j ka)) (hΘM : X.Theta S ka wL wF T ≤ X.Msup ka)
    (hsp : Submodule.span B.KO (X.Thc S.sK ka : Set (B.Cusp j ka)) = ⊤) : T0.InLat X ka la S wL wF T := by
  refine ⟨isLat_inW_loc X la ka (X.Msup ka) le_rfl (Msup_fg X ka hM) le_rfl,
    isLat_inW_loc X la ka _ hΘM ((Msup_fg X ka hM).of_le hΘM) ?_⟩
  exact (locK_le_of_span X la ka _ hsp).trans (Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (by
    unfold Formalism.MainNotions.WeightAlgebra.PJ.Theta
    exact le_sup_right))))
end Formalism.MainNotions.Gaps.EtaleWeightGaps
