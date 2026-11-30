-- Prove2me | solution 1 for GlobalTheory.KerStd.HypPair.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:33.425781+00:00
-- url     : https://prove2.me/submissions/18f241d7-b1af-455e-9414-03e87770da35

import Mathlib
import Definitions.hex_7d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementE
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_ed.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_IsHypPair
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Theorems.hex_9d.hex_ef.Thm_GlobalTheory_KerStd_HypPair_exists_unramified
import Theorems.hex_cc.hex_e8.Thm_Formalism_L2_Th1_D_fieldDataCM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (thetaS phFF NormRel)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog at1 lgF)
open GlobalTheory GlobalTheory.KerStd
namespace GlobalTheory.KerStd
namespace HypPair
theorem _root_.solution (l : ℕ) [Fact l.Prime] (h5 : 5 ≤ l) (E : Type) [Fintype E] [DecidableEq E] :
    ∃ σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l, UnrOK (MaximalUnramifiedExtension l) l σ ∧ ∃ f f' : E → (Bool × E) → MaximalUnramifiedExtension l, HypPair σ f f' := by
  obtain ⟨σ, hσ, -⟩ := Formalism.L2.Th1.D.fieldDataCM l h5
  exact ⟨σ, hσ, HypPair.exists_unramified l h5 σ hσ E⟩
end HypPair
end GlobalTheory.KerStd
