-- Prove2me | solution 1 for GlobalTheory.FixConvRow.loc_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:41:36.40248+00:00
-- url     : https://prove2.me/submissions/9bda85a8-3b83-44f6-927f-94352b0dc3c8

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotDvdAbsNormDifferent
import Definitions.hex_b2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGen
import Definitions.hex_86.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedConvOfIntegralFlagLattice
import Theorems.hex_65.hex_70.Thm_GlobalTheory_LocalGenerators_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
noncomputable section
open GlobalTheory GlobalTheory.FixConvRow
namespace GlobalTheory.FixConvRow
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥) :
    ∃ d ∈ J, d ≠ 0 ∧ ∃ s, s ∉ P.asIdeal ∧ ∀ y ∈ J, ∃ o : 𝓞 E, s * y = o * d := by
  first
  | exact @_root_.GlobalTheory.LocalGenerators.main
  | exact _root_.GlobalTheory.LocalGenerators.main
  | (apply _root_.GlobalTheory.LocalGenerators.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.LocalGenerators.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.LocalGenerators.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.LocalGenerators.main ..)
end GlobalTheory.FixConvRow
