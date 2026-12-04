-- Prove2me | solution 1 for GlobalTheory.FockBaseChange.dRho_dir_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:01:49.834586+00:00
-- url     : https://prove2.me/submissions/e8781193-040e-4be5-a04b-cb1468010b86

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_fb.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorBasisChangeEqSubstitution
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_20.hex_3a.Thm_GlobalTheory_FockCompare_hD_eq_fderiv
import Theorems.hex_58.hex_19.Thm_GlobalTheory_FockIndep_piW_lineAt
import Theorems.hex_ff.hex_eb.Thm_GlobalTheory_OrientedHeis_dLine_eq_hD
import Theorems.hex_57.hex_2a.Thm_GlobalTheory_OrientedHeis_isRealDir_lineAt
import Theorems.hex_19.hex_43.Thm_GlobalTheory_OrientedHeis_theta_sm
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.CompactHowe Matrix Complex
open scoped TensorProduct Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockBaseChange
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.FockIndep
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
include hψ hθ
namespace GlobalTheory.FockBaseChange
theorem _root_.solution (τ : D.what₂.Tau) (t : ℝ) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) :
    dRho (heisO ψ S T) θ τ ((t : ℂ) • z) f = (t : ℂ) • dRho (heisO ψ S T) θ τ z f := by
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  have hE : ∀ z g, Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z g =
      FockCompare.hD (iotaW σ T S) (piW θ T S) (omO S T) (piW θ T S (lineAt θ τ z 1)) g := fun z g =>
    dLine_eq_hD h hψ (isRealDir_lineAt hθ τ z) g
  have hs := theta_sm h hf
  have e : piW θ T S (lineAt θ τ ((t : ℂ) • z) 1) = t • piW θ T S (lineAt θ τ z 1) := by
    rw [piW_lineAt hθ, piW_lineAt hθ, Pi.single_smul]
    rfl
  funext w
  rw [Pi.smul_apply, hE, hE, e, hD_eq_fderiv _ _ _ _ hs, hD_eq_fderiv _ _ _ _ hs,
    LinearMap.map_smul, ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul, Complex.real_smul]
  push_cast
  ring
end GlobalTheory.FockBaseChange
