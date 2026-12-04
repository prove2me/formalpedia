-- Prove2me | solution 1 for GlobalTheory.T.detNorm_eq_one_of_mem_autGL_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:38:25.668907+00:00
-- url     : https://prove2.me/submissions/5e938e27-b2ed-4daa-a787-35a3abb49c98

import Mathlib
import Definitions.hex_d4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetNormSqEqOneOfMemLatticeAut
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_20.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetNormSqEqOneOfMemLatticeAutStatement
import Theorems.hex_29.hex_f8.Thm_GlobalTheory_OrbitTerm_detNorm_eq_one_of_mem_autGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∀ (j : ℕ) (Λ : Submodule (𝓞 E) (Fin j → E)), Submodule.IsLattice E Λ → ∀ γ ∈ autGL E j Λ, detNorm E j γ = 1 := by
  first | exact @GlobalTheory.OrbitTerm.detNorm_eq_one_of_mem_autGL | exact GlobalTheory.OrbitTerm.detNorm_eq_one_of_mem_autGL | (intros; apply GlobalTheory.OrbitTerm.detNorm_eq_one_of_mem_autGL <;> assumption)
end _root_.GlobalTheory.T
