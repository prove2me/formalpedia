-- Prove2me | solution 1 for MassDataLevelSSteps.localLattice_le_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:04:30.958212+00:00
-- url     : https://prove2.me/submissions/feafb572-280a-484d-b924-b34072c0052d

import Mathlib
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_StabilizerPreservesComplement
import Theorems.hex_ec.hex_ff.Thm_MassDataLevelSSteps_rational_vector_in_complement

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (v : HeightOneSpectrum (𝓞 F))
namespace MassDataLevelSSteps
theorem _root_.solution {r : ℕ} (P : Frame E n r) (A : Set (Fin n → E))
    (hA : ∀ w ∈ A, ∀ a, hE σ J (P.e a) w = 0 ∧ hE σ J (P.f a) w = 0) :
    latLoc (E := E) v A ≤ (WbSub (Fv F v) σ J P).restrictScalars (v.adicCompletionIntegers F) := by
  unfold latLoc
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact rational_vector_in_complement (σ := σ) (J := J) P x (hA x hx)
end MassDataLevelSSteps
