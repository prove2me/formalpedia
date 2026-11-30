-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.rz_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:57.079139+00:00
-- url     : https://prove2.me/submissions/c38ff5e7-8bc1-4dde-8f7a-654f5e20d646

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_c9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WedgeDetNz
import Definitions.hex_57.hex_0e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyZeroChoice
import Theorems.hex_11.hex_19.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_zFam_linearIndependent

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
theorem _root_.solution {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData X ka wL wF) (S : Scal B) (T : ℕ) (Gc : ℝ)
    (la : HeightOneSpectrum (𝓞 B.KO)) (hT : G.TiedZ S T Gc) (hZ : InContainZ G la S T) :
    finrank (Kp X la G.N) ↥(Submodule.span (Kp X la G.N)
      {v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j (X.wF0 wL wF)), ∑ i, al i = a0 D j T ∧
          θ ∈ X.Thc S.s0 (X.wF0 wL wF) ∧ v = secPow X la G.w al * emb X la G.N (X.inc _ θ)}) = G.rz := by
  have hli : LinearIndependent (Kp X la G.N) (zK G la) :=
    zFam_linearIndependent X la G.w ka G.alz G.th0 G.zc hT.2.1 hT.2.2
  have heq : Submodule.span (Kp X la G.N)
      {v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j (X.wF0 wL wF)), ∑ i, al i = a0 D j T ∧
          θ ∈ X.Thc S.s0 (X.wF0 wL wF) ∧ v = secPow X la G.w al * emb X la G.N (X.inc _ θ)} =
      Submodule.span (Kp X la G.N) (Set.range (zK G la)) := by
    refine le_antisymm hZ (Submodule.span_mono ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨G.alz k, G.th0 k, (hT.1 k).2.2.2, (hT.1 k).1, rfl⟩
  rw [heq, finrank_span_eq_card hli, Fintype.card_fin]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
