-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.sec_mem_upO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:40:36.805057+00:00
-- url     : https://prove2.me/submissions/507ec96f-da8c-4a42-ab12-d870e0e13822

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Theorems.hex_f7.hex_fa.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_emb_mem_upO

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
variable {X : PJ D B P j} (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
  {W : Submodule (𝓞 B.KO) (B.Cusp j wL)}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hw : ∀ k, w k ∈ W) (i : Fin (WeightFamilies.dimY D j + 1)) : sec X la w i ∈ upO X la N (X.emb wL W) := by
  unfold sec
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [algebraMap_smul]
  exact Submodule.smul_mem _ _ (emb_mem_upO la N ⟨w k, hw k, rfl⟩)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
