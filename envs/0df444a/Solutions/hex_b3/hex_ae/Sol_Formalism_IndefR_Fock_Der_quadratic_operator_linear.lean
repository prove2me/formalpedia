-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.quadratic_operator_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:34:00.252218+00:00
-- url     : https://prove2.me/submissions/cd0b8023-e152-4078-a8b0-af2728ed47f9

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
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
variable {Sm : Set (Mx D m n → ℂ)} {aP aM : FVar D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)}
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution [DecidableEq (FVar D m n)] (h : IsCCR Sm aP aM) (τ : D.what₂.Tau)
    (N : Fin m × Fin n → Fin m × Fin n → ℂ) {f g : Mx D m n → ℂ} (hf : f ∈ Sm) (hg : g ∈ Sm) (c : ℂ) :
    q1Op aP τ N (f + c • g) = q1Op aP τ N f + c • q1Op aP τ N g := by
  unfold q1Op
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h.linP _ c f g hf hg, h.linP _ c _ _ (h.memP _ f hf) (h.memP _ g hg), smul_add, smul_comm]
end Formalism.IndefR.Fock.Der
