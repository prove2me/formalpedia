-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.compAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:35:15.945607+00:00
-- url     : https://prove2.me/submissions/f464299b-e598-468d-a1df-74ad0bac52f7

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp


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
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution {m k n : ℕ} (ρ : D.what₂.Tau) (A : Matrix (Fin m) (Fin k) (AE D)) (B : Matrix (Fin k) (Fin n) (AE D)) :
    compAt (Eqv.thetaC D) ρ (A * B) = compAt (Eqv.thetaC D) ρ A * compAt (Eqv.thetaC D) ρ B := by
  unfold compAt
  exact Matrix.map_mul (f := (Eqv.thetaC D ρ).comp (infPart D))
end Formalism.IndefR.Fock.Der
