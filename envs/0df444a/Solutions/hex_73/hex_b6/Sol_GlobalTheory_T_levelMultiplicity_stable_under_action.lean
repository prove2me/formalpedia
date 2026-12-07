-- Prove2me | solution 1 for GlobalTheory.T.levelMultiplicity_stable_under_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:59.934807+00:00
-- url     : https://prove2.me/submissions/7c92eae8-6408-4d4b-b45f-ecdbc873080a

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelMultiplicityStableUnderAction
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelMultiplicityStableUnderActionStatement
import Theorems.hex_15.hex_31.Thm_GlobalTheory_FlagAct_finiteGroupAction_preserves_principalFlagMultiplicity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : InfFam D) (M : DSModel V S) (β : GL (Fin V.rank) (Lev.EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (g0 : Formalism.L2.DIV.G0 L.Pg L.r), ∀ T ∈ Mult θ M (levG V β (flag1L L) : Set (GA D V)) (levChi V β (flag1L L)), ∃ T' ∈ Mult θ M (levG V β (flag1L L) : Set (GA D V)) (levChi V β (flag1L L)), ∀ v, T' v = actG0 V β L g0 (T v) := by
  first | exact @GlobalTheory.FlagAct.finiteGroupAction_preserves_principalFlagMultiplicity | exact GlobalTheory.FlagAct.finiteGroupAction_preserves_principalFlagMultiplicity | (intros; apply GlobalTheory.FlagAct.finiteGroupAction_preserves_principalFlagMultiplicity <;> assumption)
end _root_.GlobalTheory.T
