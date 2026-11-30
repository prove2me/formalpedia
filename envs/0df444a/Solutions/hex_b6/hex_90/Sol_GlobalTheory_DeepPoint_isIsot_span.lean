-- Prove2me | solution 1 for GlobalTheory.DeepPoint.isIsot_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:47:59.839455+00:00
-- url     : https://prove2.me/submissions/c50230a2-e8e6-45f0-95fe-ae2cd4b92869

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_33.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallFundamentalSetRealUnipotent
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConsecutiveRatioLeRpow
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_7e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HformSpanEqZero
import Definitions.hex_09.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicPointExistsIsotropicReductionOfSmallS
import Theorems.hex_93.hex_01.Thm_GlobalTheory_Count_CentralCover_main
import Theorems.hex_53.hex_a5.Thm_GlobalTheory_Count_FirstLayer_main
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_Count_PerpStep_main
import Theorems.hex_e4.hex_a1.Thm_GlobalTheory_FiniteSumFlagMeasures_main
import Theorems.hex_03.hex_85.Thm_GlobalTheory_HermitianFormLinearity_main
import Theorems.hex_ec.hex_ef.Thm_GlobalTheory_IntegralBoundFlagMeasures_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Formalism.MainNotions.S GlobalTheory.Count Formalism.REAL Formalism.HN
noncomputable section
open GlobalTheory GlobalTheory.DeepPoint
namespace GlobalTheory.DeepPoint
theorem _root_.solution (I : AutInst) (R : Submodule (𝓞 I.E) (Fin I.n → I.E)) (h0 : R ≠ ⊥)
    (hiso : ∀ y ∈ R, ∀ z ∈ R, Formalism.UG.hform (starRingEnd I.E) I.J y z = 0) :
    I.IsIsot (Submodule.span I.E (R : Set (Fin I.n → I.E))) := by
  first
  | exact @_root_.GlobalTheory.HermitianFormLinearity.main
  | exact _root_.GlobalTheory.HermitianFormLinearity.main
  | (apply _root_.GlobalTheory.HermitianFormLinearity.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.HermitianFormLinearity.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.HermitianFormLinearity.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.HermitianFormLinearity.main ..)
end GlobalTheory.DeepPoint
