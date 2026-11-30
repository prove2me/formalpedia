-- Prove2me | solution 1 for MassDataLevelSSteps.stabilizer_preserves_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:57:49.272149+00:00
-- url     : https://prove2.me/submissions/a3950aa1-3182-4e07-b10e-3d988c948378

import Mathlib
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_StabilizerPreservesComplement
import Theorems.hex_93.hex_e2.Thm_MassDataLevelSSteps_stabilizer_fixes_isotropic_e
import Theorems.hex_27.hex_e3.Thm_MassDataLevelSSteps_stabilizer_fixes_isotropic_f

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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace MassDataLevelSSteps
theorem _root_.solution {r : ℕ} (P : Frame E n r) {h : HA R σ J} (hh : h ∈ Hsub R σ J P) {w : Fin n → R ⊗[F] E}
    (hw : WbR R σ J P w) : WbR R σ J P (lin R σ J h w) := fun i => ⟨by rw [← stabilizer_fixes_isotropic_e P hh i, hR_lin]; exact (hw i).1,
    by rw [← stabilizer_fixes_isotropic_f P hh i, hR_lin]; exact (hw i).2⟩
end MassDataLevelSSteps
