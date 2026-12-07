-- Prove2me | solution 1 for GlobalTheory.MiTop.FirstVec.simpleSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:08:06.276613+00:00
-- url     : https://prove2.me/submissions/c3c6baef-3b53-4c0f-804d-19001dadca1a

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.MiTop.FirstVec
theorem _root_.solution (d : HypDec S S₀ ρ) (z : Fin S₀.rank → D.host.E) (n : GA D S) :
    simpleSum d z n = upSum (d.pX ⬝ (mt S n ⬝ d.jX)) + ell D ρ ⬝ᵥ (d.pX *ᵥ (mt S n *ᵥ (d.j0 *ᵥ ratV z))) := by
  unfold simpleSum blockX coefX
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
end GlobalTheory.MiTop.FirstVec
