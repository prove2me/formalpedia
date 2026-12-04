-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.psi_of_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:19:43.521146+00:00
-- url     : https://prove2.me/submissions/5b0bf1d4-e56a-4686-94cb-dbcd5500d337

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_cb.hex_50.Thm_Formalism_IndefR_Eqv_isInfFam_thetaC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (D)
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (y : AF D.host.F)
    (hy : sndA D.host.F y = 0) :
    ψ y = Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) *
      ∑ ρ, Eqv.thetaC D ρ (fstA D.host.F y ⊗ₜ[D.host.F] (1 : D.host.E))) := by
  have e : y = pairA D.host.F (fstA D.host.F y) 0 := Prod.ext rfl hy
  rw [← hψ.2.2 (Eqv.thetaC D) (Eqv.isInfFam_thetaC D), psiInf, ← e]
end Formalism.IndefR.Fock.DRho
