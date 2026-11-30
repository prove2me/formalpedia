-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_proof_ed9d070d8489
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:19:12.241658+00:00
-- url     : https://prove2.me/submissions/12362112-66c3-4ca8-aa22-be65b2387d90

import Mathlib
import Definitions.hex_27.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeEmbedSt
import Definitions.hex_81.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeDecompSt
import Definitions.hex_95.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeIndepSt
import Definitions.hex_4e.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombContractSt
import Definitions.hex_78.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombCyclicSt
import Definitions.hex_08.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeBadFiniteSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_d8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSFree
import Theorems.hex_b8.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_finite_b8e274bb17e1
import Theorems.hex_d6.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_vanish_cc7a5be5dac3
import Theorems.hex_bb.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_sections_29ee987ebac1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KHFree
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace KHTheoremSFree
theorem _root_.solution (hE : KHFreeEmbed.Statement) (hD : KHFreeDecomp.Statement) (hI : KHFreeIndep.Statement)
    (hC : KHCombContract.Statement) (hY : KHCombCyclic.Statement) (hF : KHFreeBadFinite.Statement) :
    KH.TheoremSFreeStatement := by
  intro S _ K _ _ ι _ _ d
  exact ⟨fun c n => KHTheoremSFree.finite hE hD hI hC hY hF d c n,
    fun c n hn hcd => KHTheoremSFree.vanish hE hD hI hC hY d c n hn hcd,
    fun c hcd z hz => KHTheoremSFree.sections hE hD hI hC hY d c hcd z hz⟩
end KHTheoremSFree
end GroundTheory.Heights₂.Heights.Kleiman
