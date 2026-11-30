-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.uV_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:56:02.70497+00:00
-- url     : https://prove2.me/submissions/5d50cdce-554d-4a63-9150-0d5d2752b612

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Theorems.hex_12.hex_99.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jF_C
import Theorems.hex_7a.hex_51.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_uV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) (ka : WeightFamilies.Wt D j)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (a : B.KO) (F : B.Cusp j ka) :
    uV X la N ka (a • F) = jF X la N (MvPolynomial.C a) • uV X la N ka F := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_uV, coe_uV, map_smul, emb_smul, jF_C,
    algebraMap_smul (Kp X la N) (algebraMap B.KO (X.Kl la) a)]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
