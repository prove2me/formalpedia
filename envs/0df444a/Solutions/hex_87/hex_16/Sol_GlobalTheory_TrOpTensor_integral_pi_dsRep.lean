-- Prove2me | solution 1 for GlobalTheory.TrOpTensor.integral_pi_dsRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:15:54.614931+00:00
-- url     : https://prove2.me/submissions/10fdd2b1-35ce-4a05-b9d7-4c93a81a6a00

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_9e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwiseStatement
import Definitions.hex_6e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunct
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarEqRestrictedProductMeasureUnitaryFiniteAdeliStatement
import Definitions.hex_23.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFiniteIndicatorSmulArchFunctionStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralContinuousMultilinearMapPiMeasureStatement
import Definitions.hex_e4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIndicatorProjFinSmul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c5.hex_7b.Thm_GlobalTheory_AdelicU_placeOf_bijective
import Theorems.hex_d2.hex_cc.Thm_GlobalTheory_AutMult_isIrrUnitary_dsRep
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ed.hex_f5.Thm_GlobalTheory_T_integral_continuousMultilinearMap_pi_measure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S
noncomputable section
open GlobalTheory GlobalTheory.TrOpTensor
open scoped Classical
namespace GlobalTheory.TrOpTensor
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)
    (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)) [∀ w, SigmaFinite (μa w)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : ContinuousMultilinearMap ℂ M.H H) (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (y : ∀ τ, M.H τ)
    (hfa : ∀ τ, Integrable (fun z => fa (placeOf D τ) z • dsRep M τ z (y τ)) (μa (placeOf D τ))) :
    Integrable (fun x : ∀ w, GArch D.sp.cm.sig V.gram w =>
        (∏ w, fa w (x w)) • Φ (fun τ => dsRep M τ (x (placeOf D τ)) (y τ))) (Measure.pi μa) ∧
    ∫ x, (∏ w, fa w (x w)) • Φ (fun τ => dsRep M τ (x (placeOf D τ)) (y τ)) ∂Measure.pi μa =
      Φ fun τ => ∫ z, fa (placeOf D τ) z • dsRep M τ z (y τ) ∂μa (placeOf D τ) := by
  haveI : ∀ τ, CompleteSpace (M.H τ) := fun τ => (isIrrUnitary_dsRep M τ).complete
  have hgen := GlobalTheory.T.integral_continuousMultilinearMap_pi_measure D.what₂.Tau (fun τ => GArch D.sp.cm.sig V.gram (placeOf D τ))
    (fun τ => μa (placeOf D τ)) M.H H Φ (fun τ z => fa (placeOf D τ) z • dsRep M τ z (y τ)) hfa
  obtain ⟨e, he⟩ : ∃ e : D.what₂.Tau ≃ InfinitePlace D.host.F, e = Equiv.ofBijective _ (placeOf_bijective D) := ⟨_, rfl⟩
  subst he
  have hP := measurePreserving_piCongrLeft μa (Equiv.ofBijective _ (placeOf_bijective D))
  set P := MeasurableEquiv.piCongrLeft (fun w => GArch D.sp.cm.sig V.gram w)
    (Equiv.ofBijective _ (placeOf_bijective D)) with hPdef
  have hcomp : ∀ x' : ∀ τ, GArch D.sp.cm.sig V.gram (placeOf D τ),
      (∏ w, fa w (P x' w)) • Φ (fun τ => dsRep M τ (P x' (placeOf D τ)) (y τ)) =
        Φ fun τ => fa (placeOf D τ) (x' τ) • dsRep M τ (x' τ) (y τ) := by
    intro x'
    have hx : ∀ τ, P x' (placeOf D τ) = x' τ := fun τ =>
      Equiv.piCongrLeft_apply_apply (fun w => GArch D.sp.cm.sig V.gram w)
        (Equiv.ofBijective _ (placeOf_bijective D)) x' τ
    rw [ContinuousMultilinearMap.map_smul_univ,
      ← Equiv.prod_comp (Equiv.ofBijective _ (placeOf_bijective D)) (fun w => fa w (P x' w))]
    refine congrArg₂ (· • ·) (Finset.prod_congr rfl fun τ _ => ?_) (congrArg Φ (funext fun τ => ?_))
    · exact congrArg (fa (placeOf D τ)) (hx τ)
    · exact congrArg (fun z => dsRep M τ z (y τ)) (hx τ)
  have hfun : ((fun x : ∀ w, GArch D.sp.cm.sig V.gram w =>
      (∏ w, fa w (x w)) • Φ (fun τ => dsRep M τ (x (placeOf D τ)) (y τ))) ∘ P) =
      fun x' => Φ fun τ => fa (placeOf D τ) (x' τ) • dsRep M τ (x' τ) (y τ) := funext hcomp
  refine ⟨?_, ?_⟩
  · rw [← hP.integrable_comp_emb P.measurableEmbedding, hfun]
    exact hgen.1
  · rw [← hP.integral_comp' (fun x : ∀ w, GArch D.sp.cm.sig V.gram w =>
      (∏ w, fa w (x w)) • Φ (fun τ => dsRep M τ (x (placeOf D τ)) (y τ))), ← hgen.2]
    exact integral_congr_ae (.of_forall hcomp)
end GlobalTheory.TrOpTensor
