-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.pdLc_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:32.660099+00:00
-- url     : https://prove2.me/submissions/9ca56864-a3b4-4336-ba7c-69e1aa3433bd

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_69.hex_bd.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdRp_emb
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdLc_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (p : Idx D j N) (F : X.Forms) :
    pdLc X la w p (algebraMap (Rp X la N) (Lc X la w) (emb X la N F)) = 0 := by
  rw [pdLc_algebraMap, pdRp_emb, map_zero]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
