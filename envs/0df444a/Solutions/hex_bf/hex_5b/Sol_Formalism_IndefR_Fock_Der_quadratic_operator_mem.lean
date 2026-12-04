-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.quadratic_operator_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:32:34.129363+00:00
-- url     : https://prove2.me/submissions/38a273aa-a576-49dd-ba79-b83b6a4fcd8b

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_eb.hex_7f.Thm_P2M_Formalism_IndefR_Fock_Alg_sum_mem__052d103427aa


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
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
variable {Sm : Set (Mx D m n → ℂ)} {aP aM : FVar D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)}
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution [DecidableEq (FVar D m n)] (h : IsCCR Sm aP aM) (τ : D.what₂.Tau) (N : Fin m × Fin n → Fin m × Fin n → ℂ)
    {F : Mx D m n → ℂ} (hF : F ∈ Sm) : q1Op aP τ N F ∈ Sm :=
  sum_mem' h _ _ _ fun p _ => h.memP _ _ (h.memP _ _ hF)
end Formalism.IndefR.Fock.Der
