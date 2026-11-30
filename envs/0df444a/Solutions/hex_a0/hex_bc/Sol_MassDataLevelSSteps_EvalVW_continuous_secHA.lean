-- Prove2me | solution 1 for MassDataLevelSSteps.EvalVW.continuous_secHA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:07:42.288286+00:00
-- url     : https://prove2.me/submissions/f9719058-d0a2-4890-90c8-51cd36a0bbc7

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Theorems.hex_33.hex_bd.Thm_MassDataLevelSSteps_EvalVW_continuous_secM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open MassDataLevelSSteps.EvalVW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
variable (j : R' →ₗ[F] R)
variable {j}
variable {n : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable (hj : ∀ x y, j (x * y) = j x * j y)
namespace MassDataLevelSSteps.EvalVW
theorem _root_.solution [TopologicalSpace R] [TopologicalSpace R'] (hc : Continuous (Jt (E := E) j)) :
    Continuous (secHA σ J hj) := by
  have hM : Continuous (secM (E := E) (n := n) j) := continuous_secM hc
  have hG : Continuous (fun h : HA R' σ J => secGL hj (HA.mat R' σ J h)) :=
    Units.continuous_iff.2 ⟨hM.comp (Units.continuous_val.comp continuous_subtype_val),
      hM.comp (Units.continuous_coe_inv.comp continuous_subtype_val)⟩
  exact hG.subtype_mk _
end MassDataLevelSSteps.EvalVW
