-- Prove2me | solution 2 for Formalism.HermitianLatticeCounting.P.S4aux.norm_sq_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:30.272939+00:00
-- url     : https://prove2.me/submissions/c13d0d5d-6895-43ab-bffb-7f0b14499842

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_49.hex_2e.Def_Formalism_SobolevGaussianKernels_KernelBoundRel
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P Formalism.HermitianLatticeCounting.P.S4aux
open Formalism.HermitianLatticeCounting.S4 Formalism.SL.IwahoriBlocks Finset
theorem solution {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : V) :
    ((‖x‖ : ℝ) : ℂ) ^ 2 = inner ℂ x x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
