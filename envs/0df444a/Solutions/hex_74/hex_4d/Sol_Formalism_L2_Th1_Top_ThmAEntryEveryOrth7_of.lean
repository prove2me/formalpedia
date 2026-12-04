-- Prove2me | solution 1 for Formalism.L2.Th1.Top.ThmAEntryEveryOrth7_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:41:44.114+00:00
-- url     : https://prove2.me/submissions/8461bef1-4d03-4c99-aa1c-3ce9db338fc6

import Definitions.hex_08.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussEveryInt7
import Definitions.hex_45.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussEveryOrth7
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_de.hex_b1.Def_Formalism_GaussJetBounds_OneLetterGaussJets_GainDominatesOddLevelSum
import Definitions.hex_c2.hex_03.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_EvenDegreeWeightBounds
import Theorems.hex_2b.hex_ef.Thm_Formalism_L2_Th1_Top_matrix_entries_all_disc_seven
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_71.hex_dd.Thm_Formalism_L2_Th1_CM_cm2
import Theorems.hex_5b.hex_ff.Thm_Formalism_L2_Th1_CM_cm3
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_31.hex_2e.Thm_Formalism_L2_Th1_D_nrcmOfCM4
import Theorems.hex_00.hex_c8.Thm_ReciprocityTheory_ChartRestriction_L1_cm2
import Theorems.hex_5d.hex_b8.Thm_ReciprocityTheory_ChartRestriction_L1_cm3
import Theorems.hex_21.hex_d5.Thm_ReciprocityTheory_ChartRestriction_L1_cm4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.L2.Th1.CM (cm2 cm3 cm4)
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hS : OrthShape) : ThmAEntryEveryOrth7 := by
  intro dK L hsq hd4 hcm l _ h5 hd hin ι g2 g3 ε hg hε hth
  obtain ⟨s2, hs2, ⟨c, hc, e2, e3, es⟩, hN⟩ :=
    nrcmOfCM4 cm4 dK L hsq hd4 hcm l h5 hd hin ι g2 g3 ε hg hε hth
  refine ⟨s2, c, hc, hs2, e2, e3, es, ?_⟩
  intro σ hσ F hF d N0 N1 _ hd2 hev hN0' ιr _ _ om oms hO hT hζ n _ f f' hH ω₀ hω hω2 κ _ r s N hr hN0 hlN hs
  obtain ⟨U0, Φ, hU, hΦ, hsim, hΘ⟩ := hS l h5 (Formalism.L2.Th1.F.scalePair L c hc) ι g2 g3 ε s2 e2 e3 es
    hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hε hth σ hσ F hF (hN σ hσ) N0 N1 ιr n f f' hH ω₀ hω hω2 κ r s N
    hr hN0 hlN hs
  rw [hΘ]
  exact matrix_entries_all_disc_seven l h5 g2 g3 ε hg.2.2.1 hg.2.2.2.1 hε hth σ hσ F hF s2 (hN σ hσ) d N0 N1 hd2 hev hN0' ιr om oms hO hT hζ U0 Φ hU hΦ hsim
end Formalism.L2.Th1.Top
