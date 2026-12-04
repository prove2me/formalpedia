-- Prove2me | solution 1 for GlobalTheory.Ker.FockAlg.fock_vec_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:40:26.869162+00:00
-- url     : https://prove2.me/submissions/a7b81799-ab16-4d31-84b3-e76de4a08e97

import Mathlib
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergDerivativeThetaFunctionLaws
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Theorems.hex_9c.hex_d6.Thm_GlobalTheory_Ker_FockAlg_pure_one
import Theorems.hex_15.hex_f6.Thm_GlobalTheory_Ker_FockAlg_pure_mem
import Theorems.hex_fc.hex_fb.Thm_GlobalTheory_Ker_FockAlg_pure_X_mul
import Theorems.hex_b2.hex_0c.Thm_GlobalTheory_Ker_FockAlg_pure_add
import Theorems.hex_64.hex_8c.Thm_GlobalTheory_Ker_FockAlg_pure_comm
import Theorems.hex_d4.hex_50.Thm_GlobalTheory_Ker_FockAlg_th_add
import Theorems.hex_3e.hex_1f.Thm_GlobalTheory_Ker_FockAlg_th_smul
import Theorems.hex_8a.hex_e6.Thm_GlobalTheory_Ker_FockAlg_rho_add
import Theorems.hex_3b.hex_2a.Thm_GlobalTheory_Ker_FockAlg_rho_smul
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_Ker_FockAlg_aPlus_th
import Theorems.hex_91.hex_bc.Thm_GlobalTheory_Ker_FockAlg_aPlus_add
import Theorems.hex_8d.hex_85.Thm_GlobalTheory_Ker_FockAlg_aPlus_smul
import Theorems.hex_6e.hex_9f.Thm_GlobalTheory_Ker_FockAlg_aPlus_rho
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Ker_FockAlg_aPlus_comm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.FockAlg
variable {D : D7} {S T : HSp D} (C : Ctx S T)
variable (τ : D.what₂.Tau) (J : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ)
  (z : Matrix (Fin T.rank) (Fin S.rank) ℂ)
namespace GlobalTheory.Ker.FockAlg
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ B, C.IsB B → ∀ BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ, ∀ f, C.IsTh f → ∀ Q : MvPolynomial (FVar D T.rank S.rank) ℂ, C.IsTh (pureTensorO C.ψ C.θ S T (fun _ => 1) (C.sB B) BS B f Q) ∧ (∀ v, pureTensorO C.ψ C.θ S T (fun _ => 1) (C.sB B) BS B f (MvPolynomial.X v * Q) = aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS B v (pureTensorO C.ψ C.θ S T (fun _ => 1) (C.sB B) BS B f Q)) ∧ pureTensorO C.ψ C.θ S T (fun _ => 1) (C.sB B) BS B f 1 = f ∧ (∀ f', C.IsTh f' → C.fvec B (f + f') Q = C.fvec B f Q + C.fvec B f' Q) ∧ (∀ a : ℂ, C.fvec B (a • f) Q = a • C.fvec B f Q) ∧ ∀ u, IsFinPt u → C.fvec B (C.rho u f) Q = C.rho u (C.fvec B f Q) := by
  intro D S T C B hB BS f hf Q
  have hA : ∀ (BS' : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) i g, C.IsTh g →
      C.IsTh (aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i g) :=
    fun BS' i g hg => aPlus_th C i.1 (cplxO 1 (C.sB B i.1)) (unitMap (BS' i.1) (B i.1) i.2.1 i.2.2) hg
  have hc : ∀ (BS' : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) i j g, C.IsTh g →
      aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i
        (aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B j g) =
      aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B j
        (aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i g) :=
    fun BS' i j g hg => aPlus_comm C i.1 (unitMap (BS' i.1) (B i.1) i.2.1 i.2.2) hB j.1
      (unitMap (BS' j.1) (B j.1) j.2.1 j.2.2) hg
  have hadd : ∀ (BS' : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) i g g', C.IsTh g → C.IsTh g' →
      aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i (g + g') =
      aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i g +
        aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i g' :=
    fun BS' i g g' hg hg' => aPlus_add C i.1 (cplxO 1 (C.sB B i.1)) (unitMap (BS' i.1) (B i.1) i.2.1 i.2.2) hg hg'
  have hsm : ∀ (BS' : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) i (a : ℂ) g, C.IsTh g →
      aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i (a • g) =
      a • aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i g :=
    fun BS' i a g hg => aPlus_smul C i.1 (cplxO 1 (C.sB B i.1)) (unitMap (BS' i.1) (B i.1) i.2.1 i.2.2) a hg
  have hr : ∀ (BS' : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) u, IsFinPt u → ∀ i g, C.IsTh g →
      aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i (C.rho u g) =
      C.rho u (aPlusAll (heisO C.ψ S T) C.θ (fun τ => cplxO 1 (C.sB B τ)) BS' B i g) :=
    fun BS' u hu i g hg => aPlus_rho C i.1 (cplxO 1 (C.sB B i.1)) (unitMap (BS' i.1) (B i.1) i.2.1 i.2.2) hu hg
  have tadd : ∀ g g' : WO S T → ℂ, C.IsTh g → C.IsTh g' → C.IsTh (g + g') := fun _ _ h h' => th_add C h h'
  have tsm : ∀ (a : ℂ) (g : WO S T → ℂ), C.IsTh g → C.IsTh (a • g) := fun a _ h => th_smul C a h
  refine ⟨pure_mem tadd tsm (hA BS) hf Q, fun v => pure_X_mul tadd tsm (hA BS) (hc BS) (hadd BS) (hsm BS) hf Q v,
    pure_one f, fun f' hf' => pure_add (hA _) (hadd _) hf hf' Q, fun a => ?_, fun u hu => ?_⟩
  · exact pure_comm (hA _) (fun g => a • g) (fun g g' => smul_add a g g') (fun b g => smul_comm a b g)
      (fun i g hg => hsm _ i a g hg) hf Q
  · exact pure_comm (hA _) (C.rho u) (rho_add C u) (rho_smul C u) (hr _ u hu) hf Q
end GlobalTheory.Ker.FockAlg
