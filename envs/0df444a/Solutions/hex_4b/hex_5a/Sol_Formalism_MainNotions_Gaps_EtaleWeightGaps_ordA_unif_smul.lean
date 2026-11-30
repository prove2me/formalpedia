-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.ordA_unif_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:48:38.996473+00:00
-- url     : https://prove2.me/submissions/2be75660-d5e3-4eba-be0c-0bba7341ff32

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7d.hex_ee.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isDVRAt_of_curve
import Theorems.hex_15.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_curve
import Theorems.hex_e9.hex_0e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ordV_smul
import Theorems.hex_37.hex_a2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_one
import Theorems.hex_7d.hex_90.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_pow_smul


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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hC : Q.InCurve) (ζ : PtsG G la) (e : ℕ) (a : SectionSheafQuotient X la G.w wF) :
    Q.ordA ζ (algebraMap (Op X la G.N) (Kp X la G.N) (unifO X la G.N ^ e) • a) =
      (((e : ℤ) * (ep (unifO X la G.N) ζ : ℤ) : ℤ) : WithTop ℤ) + Q.ordA ζ a := by
  have := isDVRAt_of_curve Q hC ζ
  have hU := isUnif_of_curve Q hC
  have h1 : algebraMap (Op X la G.N) (Kp X la G.N) (unifO X la G.N ^ e) • a =
      (algebraMap (Op X la G.N) (OsK X la G.w) (unifO X la G.N ^ e)) • a := by
    rw [IsScalarTower.algebraMap_apply (Op X la G.N) (Kp X la G.N) (OsK X la G.w)]
    exact (algebraMap_smul (OsK X la G.w) _ a).symm
  unfold LocalPointData.ordA
  rw [h1, ordV_smul Q.c ζ hU hC.2.2, Algebra.algebraMap_eq_smul_one, ord_pow_smul ζ hU, ord_one ζ hU, add_zero]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
