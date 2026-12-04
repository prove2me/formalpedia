-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.contDiff_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:35:20.369783+00:00
-- url     : https://prove2.me/submissions/af12b4f0-4299-4d62-b652-c4d611bd3774

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_f8.hex_96.Thm_Formalism_IndefR_Fock_DRho_finPart_Lb
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (x : WO S T) : ContDiff ℝ ∞ (G f x) := by
  let b := Module.finBasis ℝ (V D T.rank S.rank)
  let φ : (Fin (Module.finrank ℝ (V D T.rank S.rank)) → ℝ) →ₗ[ℝ] V D T.rank S.rank := b.equivFun.symm.toLinearMap
  let L' : (Fin (Module.finrank ℝ (V D T.rank S.rank)) → ℝ) →+ WO S T := (Lb D _ _).comp φ.toAddMonoidHom
  have hc : Continuous L' := continuous_Lb.comp (LinearMap.continuous_of_finiteDimensional φ)
  have h := hf.smooth _ L' hc (fun t => by ext i j; exact finPart_Lb _ i j) x
  let ψ' : V D T.rank S.rank →L[ℝ] (Fin (Module.finrank ℝ (V D T.rank S.rank)) → ℝ) :=
    LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  have e : G f x = (fun s => f (x + L' s)) ∘ ψ' := by
    funext u
    show f (x + Lb D _ _ u) = f (x + Lb D _ _ (b.equivFun.symm (b.equivFun u)))
    rw [LinearEquiv.symm_apply_apply]
  rw [e]
  exact h.comp ψ'.contDiff
end Formalism.IndefR.Fock.DRho
