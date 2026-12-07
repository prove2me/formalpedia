-- Prove2me | solution 2 for Formalism.L2.Ker.TI.HV_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:26:45.832298+00:00
-- url     : https://prove2.me/submissions/6eefc4f2-2b9c-4191-8d17-fb51cd9e688b

import Mathlib
import Definitions.hex_d5.hex_51.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThIndEqAmbOfOf
import Definitions.hex_81.hex_ee.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MLConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TI
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open Formalism.L2.Th1.H (IsIsom imgLat)
variable {X : Fields} (A : Amb X) {a b : ℕ}
theorem solution (sc : ℝ) (z w : VCx X.Tau a b) :
    HV sc z w = (sc : ℂ) * ∑ τ, (zM z τ * (zM w τ).conjTranspose).trace := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
