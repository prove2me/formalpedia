-- Prove2me | solution 1 for GlobalTheory.T.exists_innerStepIntertwiners_thetaChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:13:58.09838+00:00
-- url     : https://prove2.me/submissions/3a15db3d-6f57-4efc-8d9c-a4c30233a034

import Mathlib
import Definitions.hex_e4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInnerStepIntertwinersThetaChain
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_10.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInnerStepIntertwinersThetaChainStatement
import Theorems.hex_df.hex_c6.Thm_GlobalTheory_Chain_ExItY_ex_ItY_holds
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → HostHyp D → R.IsChainW → R.ex_ItY := by
  first | exact @GlobalTheory.Chain.ExItY.ex_ItY_holds | exact GlobalTheory.Chain.ExItY.ex_ItY_holds | (intros; apply GlobalTheory.Chain.ExItY.ex_ItY_holds <;> assumption)
end _root_.GlobalTheory.T
