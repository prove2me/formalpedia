-- Prove2me | solution 1 for GlobalTheory.T.exists_localComponent_adelicAddChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:46:15.111146+00:00
-- url     : https://prove2.me/submissions/20270000-81ba-413e-bf76-2c4538f8b435

import Mathlib
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalComponentAdelicAddChar
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_29.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalComponentAdelicAddCharStatement
import Theorems.hex_88.hex_26.Thm_GlobalTheory_LocalComponentChar_exists_localChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ v : HeightOneSpectrum (𝓞 F), LocalAdditiveCharacterDual.IndexFinite F ψ v → ∃ χ : AddChar (Fv F v) ℂ, PlaceSplittingTypes.IsLocalChar F v χ ∧ ∀ t, χ t = psiV F ψ v t := by
  first | exact @GlobalTheory.LocalComponentChar.exists_localChar | exact GlobalTheory.LocalComponentChar.exists_localChar | (intros; apply GlobalTheory.LocalComponentChar.exists_localChar <;> assumption)
end _root_.GlobalTheory.T
