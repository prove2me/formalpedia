-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.pt_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:58:54.963302+00:00
-- url     : https://prove2.me/submissions/e97729d9-4dc3-4edc-be2a-838626f4695a

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_41.hex_d0.Thm_Formalism_IndefR_Fock_Der_creation_add
import Theorems.hex_4c.hex_d9.Thm_Formalism_IndefR_Fock_Alg_ccrMemAbs
import Theorems.hex_f8.hex_ed.Thm_Formalism_IndefR_Fock_Alg_creation_smul
import Theorems.hex_9a.hex_8e.Thm_Formalism_IndefR_Fock_Alg_opPow_add_single
import Theorems.hex_62.hex_2e.Thm_Formalism_IndefR_Fock_Alg_opPow_mem
import Theorems.hex_51.hex_86.Thm_Formalism_IndefR_Fock_Alg_pt_monomial
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
open Formalism.IndefR.Fock.Alg
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (l : ι) (P : MvPolynomial ι ℂ) :
    pureTensorL aP v (MvPolynomial.X l * P) = aP l (pureTensorL aP v P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial k c =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, pt_monomial, pt_monomial,
      add_comm (Finsupp.single l 1) k, opPow_add_single h hv, creation_smul h l c (opPow_mem h hv k)]
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, hp, hq,
      creation_add h l (ccrMemAbs Sm aP aM v h hv p) (ccrMemAbs Sm aP aM v h hv q)]
end Formalism.IndefR.Fock.Der
