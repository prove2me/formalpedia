-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.pdRp_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:58:07.054137+00:00
-- url     : https://prove2.me/submissions/61a9aa67-9c9b-4093-8b72-749769aea8e6

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_86.hex_b6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdRp_bcV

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (p : Idx D j N) (F : X.Forms) : pdRp X la N p (emb X la N F) = 0 := by
  rw [show emb X la N F = bcV X la N ((1 : X.Kl la) ⊗ₜ[B.KO] F) from rfl]
  exact pdRp_bcV X la p _
end Formalism.MainNotions.Gaps.EtaleWeightGaps
