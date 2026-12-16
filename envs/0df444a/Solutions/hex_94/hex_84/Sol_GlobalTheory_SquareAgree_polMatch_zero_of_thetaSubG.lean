-- Prove2me | solution 1 for GlobalTheory.SquareAgree.polMatch_zero_of_thetaSubG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:57:46.164562+00:00
-- url     : https://prove2.me/submissions/a0052095-989c-42e4-9bf6-e4ed907e7669

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityFiniteOfUnitary
import Definitions.hex_fd.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianIdentityStatement
import Definitions.hex_e1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianSumStatement
import Definitions.hex_be.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HoweDualityRealPlacesTrivialCharFockLiftSmallPaiStatement
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianKernelStatement
import Definitions.hex_9e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsRealFinite
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_T_howeDuality_realPlaces_trivialChar_fockLift_smallPair
import Theorems.hex_38.hex_fc.Thm_GlobalTheory_T_howe_duality_finite_of_unitary
import Theorems.hex_74.hex_62.Thm_GlobalTheory_T_matched_maps_gaussian_identity
import Theorems.hex_c9.hex_a4.Thm_GlobalTheory_T_matched_maps_gaussian_kernel
import Theorems.hex_29.hex_50.Thm_GlobalTheory_T_matched_maps_gaussian_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory GlobalTheory.SquareAgree
namespace GlobalTheory.SquareAgree
theorem _root_.solution : GlobalTheory.Published.HoweDualityUnitary → GlobalTheory.Published.HoweDualityReal → GlobalTheory.Published.MinguezThetaGL → GlobalTheory.FunPr.Hypotheses₂ → ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
    (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (Γ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (Xc : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E)
    (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ Γ.V Γ.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ Γ.V' Γ.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a')
    (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched Bs Γ Xc om om' R Rf →
    ∀ N : Submodule ℂ ((Fin a' × Fin (a + a') → AF F) → ℂ), IsThetaSubG Γ.M' Bs.ψ Bs.emb om' N →
      N ≠ algD Γ.M' Bs.ψ Bs.emb → ∀ Φ ∈ N, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.PolMatch Bs Γ Xc R Rf 0 Φ := by
  intro hU hR hMg hP F E _ _ _ _ _ σ a a' Bs Γ Xc om om' R Rf hM N hN hne Φ hΦ
  have hFin := GlobalTheory.T.howe_duality_finite_of_unitary hP hU
  refine GlobalTheory.T.matched_maps_gaussian_kernel F E σ Bs a a' Γ Xc om om' R Rf hM (fun v => ?_)
    (GlobalTheory.T.howeDuality_realPlaces_trivialChar_fockLift_smallPair hR F E σ Bs a a' Γ Xc om om' R Rf hM) N hN hne Φ hΦ
  rcases isEmpty_or_nonempty (E →ₐ[F] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) with h | h
  · exact GlobalTheory.T.matched_maps_gaussian_identity hFin F E σ Bs a a' Γ Xc om om' R Rf hM v h
  · exact GlobalTheory.T.matched_maps_gaussian_sum hP hMg F E σ Bs a a' Γ Xc om om' R Rf hM v h
end GlobalTheory.SquareAgree
