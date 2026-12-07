-- Prove2me | solution 1 for GlobalTheory.MtRead.WtEmb.psi_rhoVr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:31:16.342491+00:00
-- url     : https://prove2.me/submissions/0c93e090-1951-4468-a5b1-e16d65f0cdd3

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisConjDefiniteFormsSemilinearEquiv
import Definitions.hex_b4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunctionStatement
import Definitions.hex_cf.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockHarmonicValueSpaceMapEqDualWeylModuleFunctioStatement
import Definitions.hex_cc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffPolynomialEqZeroOfVanishingOnGLFamily
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_7a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameKeepsMatricesMatchesRationalPointsStatement
import Definitions.hex_06.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeightEmbeddingHarmonicPolynomialsLattices
import Theorems.hex_a3.hex_0f.Thm_GlobalTheory_MtRead_WtEmb_cfn_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_78.hex_ec.Thm_GlobalTheory_ExportSeries_coefFn_rhoVr
import Theorems.hex_ec.hex_95.Thm_GlobalTheory_ExportSeries_fockGL_mem_harm
import Theorems.hex_ce.hex_6c.Thm_GlobalTheory_ExportSeries_harmFn_fockGL
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_78.hex_59.Thm_GlobalTheory_T_harmonic_polynomial_eq_zero_of_function
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK)
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MtRead
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.MtRead GlobalTheory.MtRead.WtEmb
variable {D : D7}
namespace GlobalTheory.MtRead.WtEmb
theorem _root_.solution {m n : ℕ} {w : Weight D n} {B : GLR D n} (hw : w.Good) (hm : ∀ τ, w.p τ + w.q τ ≤ m)
    {Ψ : VV ℂ w.lam →ₗ[ℂ] PolF D m n} (h1 : ∀ F, Ψ F ∈ harm m w B) (h2 : ∀ F, harmFn m w B (Ψ F) = cfn w.lam F)
    (γ : GL (Fin n) D.host.E) (F : VV ℂ w.lam) :
    Ψ (rhoVr (tauE D) w.lam γ F) = fockGL m w B (embGL (tauE D) γ) (Ψ F) := by
  refine sub_eq_zero.1 (GlobalTheory.T.harmonic_polynomial_eq_zero_of_function D m n w B hw hm _ (sub_mem (h1 _) (fockGL_mem_harm w B _ (h1 _))) ?_)
  funext x
  rw [map_sub, Pi.sub_apply, h2, harmFn_fockGL, h2, Pi.zero_apply, sub_eq_zero, cfn_apply, cfn_apply,
    coefFn_rhoVr (RingHom.id ℂ) (fun τ => RingHom.id_comp _)]
end GlobalTheory.MtRead.WtEmb
