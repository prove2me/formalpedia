-- Prove2me | solution 1 for GlobalTheory.LevGChar.i_detT_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:44:40.386693+00:00
-- url     : https://prove2.me/submissions/ee6fe95d-c402-4df8-a969-d02115241d58

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
import Theorems.hex_9b.hex_18.Thm_GlobalTheory_LevGChar_detT_mul_of
import Theorems.hex_23.hex_97.Thm_GlobalTheory_LevGChar_detT_coe
import Theorems.hex_33.hex_74.Thm_GlobalTheory_LevGChar_detT_res
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
namespace GlobalTheory.LevGChar
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (r : ℕ) (x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) :
    NX.InParah v r x → NX.InParah v r y → Valued.v (NX.detT r (x * y) - NX.detT r x * NX.detT r y) < 1 := by
  intro hx hy
  rw [← detT_coe r (x * y) (int_mul hx.1 hy.1), ← detT_coe r x hx.1, ← detT_coe r y hy.1]
  have e : ((NX.detT r (intM (x * y) (int_mul hx.1 hy.1)) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) -
      ((NX.detT r (intM x hx.1) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) * ((NX.detT r (intM y hy.1) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) =
      ((NX.detT r (intM (x * y) (int_mul hx.1 hy.1)) - NX.detT r (intM x hx.1) * NX.detT r (intM y hy.1) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) := by
    push_cast; rfl
  rw [e, ← res_zero, map_sub, map_mul, detT_res, detT_res, detT_res, resM_mul hx.1 hy.1, detT_mul_of (bt_parah hx), sub_self]
end GlobalTheory.LevGChar
