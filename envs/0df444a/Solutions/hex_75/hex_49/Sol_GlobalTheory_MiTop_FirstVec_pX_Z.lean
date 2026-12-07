-- Prove2me | solution 1 for GlobalTheory.MiTop.FirstVec.pX_Z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:56:16.133563+00:00
-- url     : https://prove2.me/submissions/bde33e7b-d835-4de3-9257-17de1d321b09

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
theorem _root_.solution (d : HypDec S S₀ ρ) (y : Fin S₀.rank → AE D) : d.pX *ᵥ (d.j0 *ᵥ y) = 0 := by
  rw [Matrix.mulVec_mulVec, d.pX_j0, Matrix.zero_mulVec]
end GlobalTheory.MiTop.FirstVec
