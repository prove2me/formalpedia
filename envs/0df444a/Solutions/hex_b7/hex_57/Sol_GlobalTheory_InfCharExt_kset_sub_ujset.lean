-- Prove2me | solution 1 for GlobalTheory.InfCharExt.kset_sub_ujset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:11:31.569156+00:00
-- url     : https://prove2.me/submissions/3a6e3c11-7ddb-49ff-a96a-1ffb3ea89131

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtensionStatement
import Definitions.hex_f0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShiftStatement
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_df.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfinitesimalCharacterExtension
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.InfCharExt
variable {n : ℕ}
namespace GlobalTheory.InfCharExt
theorem _root_.solution (ε : Fin n → Bool) : ∀ g ∈ Kset ε, g ∈ UJset ε := by
  intro g hg
  obtain ⟨hu, hc⟩ := hg
  show gᴴ * Jm ε * g = Jm ε
  have h1 : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc]
  rw [show gᴴ = star g from rfl, h1, Matrix.one_mul]
end GlobalTheory.InfCharExt
