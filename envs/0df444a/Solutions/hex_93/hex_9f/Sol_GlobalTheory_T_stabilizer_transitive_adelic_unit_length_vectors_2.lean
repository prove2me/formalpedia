-- Prove2me | solution 2 for GlobalTheory.T.stabilizer_transitive_adelic_unit_length_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:53.190477+00:00
-- url     : https://prove2.me/submissions/7b9db78b-1627-464e-ac4a-52a7fb0bee83

import Mathlib
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectors
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectorsStatement
import Theorems.hex_d9.hex_cd.Thm_GlobalTheory_FinOrbit_exists_stab_mul_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (s : Bool) (x : Fin I.n → I.E) (xf g : I.Gf), star x ⬝ᵥ (I.J *ᵥ x) = sgn I.E s → x ∈ lamX I (1, xf) → x ∈ lamX I (1, g) → ∃ h : I.Gf, (I.fmat h *ᵥ fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i)) = (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i)) ∧ ∃ k ∈ I.Kset, g = h * xf * k := by
  first | exact @GlobalTheory.FinOrbit.exists_stab_mul_level | exact GlobalTheory.FinOrbit.exists_stab_mul_level | (intros; apply GlobalTheory.FinOrbit.exists_stab_mul_level <;> assumption)
end _root_.GlobalTheory.T
