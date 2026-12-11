-- Prove2me | solution 1 for DiscreteGroups.T1.G.CP.pairBd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:24:25.337121+00:00
-- url     : https://prove2.me/submissions/764be0c8-ecd5-4aa4-bc44-59844ebb546b

import Definitions.hex_63.hex_49.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairB
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Definitions.hex_39.hex_fd.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegrableOfBd
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_b7.hex_a2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CuspRapidDecayGL_CuspRapidDecaySiegelGL
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_f0.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairD
import Theorems.hex_d4.hex_05.Thm_DiscreteGroups_T1_G_CP_cp_vol
import Theorems.hex_e8.hex_42.Thm_DiscreteGroups_T1_G_CP_cp_pairG
import Theorems.hex_94.hex_ea.Thm_DiscreteGroups_T1_G_CP_cp_supp
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_08.hex_be.Thm_PositivityTheory_Rg_HF_GL_cuspRapidDecaySiegelGL
import Theorems.hex_12.hex_1a.Thm_PositivityTheory_S2_CuspBdd_cuspRapidDecaySiegelGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G.CP
theorem _root_.solution : PairBd := by
  intro E _ _ _ n hn D ψ φ u Ω hψ hZ hφ hu hus hΩ
  obtain ⟨C, hC⟩ := cp_pairG PositivityTheory.S2.CuspBdd.cuspRapidDecaySiegelGL hψ hZ hφ hu hus hΩ
  exact ⟨C, hC, cp_supp D (cp_vol hn D) hus⟩
end DiscreteGroups.T1.G.CP
