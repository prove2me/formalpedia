-- Prove2me | solution 2 for GlobalTheory.LKTorus.KerOne.cE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:45.773486+00:00
-- url     : https://prove2.me/submissions/92d6c97b-7bde-47b1-8096-c9f30ae00598

import Mathlib
import Definitions.hex_de.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemShaKernelIffLocallyTrivial
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromKSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.KerOne
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
variable [Algebra.IsQuadraticExtension K L]
theorem solution (c : L →ₐ[ℚ] L) (hcK : ∀ x : K, c (algebraMap K L x) = algebraMap K L x) (x : L) :
    cE c hcK x = c x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
