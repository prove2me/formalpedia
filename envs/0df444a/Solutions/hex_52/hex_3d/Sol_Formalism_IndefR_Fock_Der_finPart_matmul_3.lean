-- Prove2me | solution 3 for Formalism.IndefR.Fock.Der.finPart_matmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:31:12.790803+00:00
-- url     : https://prove2.me/submissions/b9ae087c-4f7e-4617-baa5-7eea0a5a4420

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.DRho
open scoped TensorProduct
theorem solution {m k n : ℕ} (A : Matrix (Fin m) (Fin k) (AE D)) (B : Matrix (Fin k) (Fin n) (AE D)) :
    (A * B).map (finPart D) = A.map (finPart D) * B.map (finPart D) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold map; try unfold finPart; try unfold A.map; first | rfl | omega | ring | norm_num | simp_all | grind)
