-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Op.irreducible_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:00:37.29114+00:00
-- url     : https://prove2.me/submissions/96ccd940-8b87-44ed-83aa-f5fedec32651

import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SUnitsEulerDifference
import Definitions.hex_40.hex_37.Def_Formalism_GaussIdealIdentity_GaussIdealPrimality_GaussLocalizationLengthHolds
import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Theorems.hex_20.hex_0c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_maximalIdeal_eq
import Theorems.hex_14.hex_7b.Thm_Formalism_DV_GaussP_maximalIdeal_eq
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace Op
theorem _root_.solution {ϖ : X.Ol la} (h : Irreducible ϖ) :
    Irreducible (algebraMap (X.Ol la) (Op X la N) ϖ) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, Op.maximalIdeal_eq, h.maximalIdeal_eq, Ideal.map_span,
    Set.image_singleton]
end Op
end Formalism.MainNotions.Gaps.EtaleWeightGaps
