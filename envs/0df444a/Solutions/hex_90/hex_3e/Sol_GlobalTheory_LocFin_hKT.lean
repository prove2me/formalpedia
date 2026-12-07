-- Prove2me | solution 1 for GlobalTheory.LocFin.hKT
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T13:20:29.902124+00:00
-- url     : https://prove2.me/submissions/7a74215f-d985-415b-a06b-9a2ee1676254

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_f1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverseStatement
import Definitions.hex_3a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitCompactModCentralizerSeparableLocalStatement
import Definitions.hex_e2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactGeCompactPartTwistedCentralizerStatement
import Definitions.hex_e4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCommutingTwistedConjCompactMemTwistedCentralStatement
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Theorems.hex_1b.hex_b2.Thm_GlobalTheory_T_continuous_involutive_local_transpose_inverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocFin
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (w : Pl E), Continuous (thL n w) ∧ ∀ g : GLw n w, thL n w (thL n w g) = g := by
  exact GlobalTheory.T.continuous_involutive_local_transpose_inverse
