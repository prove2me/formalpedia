-- Prove2me | solution 1 for GlobalTheory.T.fockGaussianReading_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:39:35.25249+00:00
-- url     : https://prove2.me/submissions/523e6c68-b894-49bf-a86c-b56c468b16e5

import Mathlib
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianReadingDifferentiable
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_49.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianReadingDifferentiableStatement
import Theorems.hex_58.hex_97.Thm_GlobalTheory_FockEntire_rd_differentiable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (σ : (D.what₂.Tau → ℂ) →+ AE D), IsStdChar D ψ (-1) → GlobalTheory.FockCompare.Chart θ σ → ∀ (S T : HSp D) (A : GlobalTheory.ChainFr.Fr S) (B : GlobalTheory.ChainFr.Fr T) (f : WO S T → ℂ), GlobalTheory.ChainFr.IsVacF ψ θ A B f → ∀ x, Differentiable ℂ (rd ψ σ A B f x) := by
  first | exact @GlobalTheory.FockEntire.rd_differentiable | exact GlobalTheory.FockEntire.rd_differentiable | (intros; apply GlobalTheory.FockEntire.rd_differentiable <;> assumption)
end _root_.GlobalTheory.T
