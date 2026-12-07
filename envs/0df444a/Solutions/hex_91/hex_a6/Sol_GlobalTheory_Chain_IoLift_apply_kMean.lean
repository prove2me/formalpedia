-- Prove2me | solution 1 for GlobalTheory.Chain.IoLift.apply_kMean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:42.98836+00:00
-- url     : https://prove2.me/submissions/a8fad2a7-efa2-4eba-b6ca-76f3ea1052e3

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_9c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHolds
import Definitions.hex_66.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoUnitaryPair
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_12.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstitutionTotalDegreeLe
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultTEqZero
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_02.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoIntertwinerSmallerFockToDiscreteSeries
import Definitions.hex_83.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivariantMapCarriesGelfandInvariantToFunction
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_ExistsHaarFundDom
import Definitions.hex_09.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarOfComm
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemRangeMapSubtypeOfContr
import Definitions.hex_1d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerLeFinset
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InclTprodUpdate
import Definitions.hex_85.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsKActOfStable
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsIrrOfEquiv
import Definitions.hex_83.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryImage
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupportOfAdmissible
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfContr
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoverKerOfDown
import Definitions.hex_64.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocKerOfCoverKer
import Definitions.hex_a0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEmbeddingSkew
import Definitions.hex_59.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspGrowOfMemSpan
import Definitions.hex_34.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfContinuous
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignBlockDeterminantNeZeroOfMemMaxCompact
import Definitions.hex_66.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KMeanMemKFinOfCoefFam
import Definitions.hex_d7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnMulRight
import Definitions.hex_d4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ItEqSumKMean
import Definitions.hex_46.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralForm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_dc.hex_2b.Thm_Formalism_REAL_maximal_compact_facts
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin
import Theorems.hex_33.hex_e8.Thm_GlobalTheory_MultGelf_mem_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_66.hex_cb.Thm_GlobalTheory_SmVec_conj_mem_UH
import Theorems.hex_f8.hex_2d.Thm_GlobalTheory_SmVec_sigma_mem
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmVec_trRep_conj
import Theorems.hex_ca.hex_d7.Thm_GlobalTheory_SmoothAverage_kMean_smooth
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.PointAtPlaceHom
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
variable {M : DSModel V S} {M' : DSModel W S'}
namespace GlobalTheory.Chain.IoLift
theorem _root_.solution {θ : InfFam D} {J : Set (GA D V)} {χ : GA D V → ℂ} {T : MMap M} (hT : IsMultMap θ M J χ T)
    (τ : D.what₂.Tau) {e : Formalism.REAL.KG (M.ε τ) → ℂ} (he : Continuous e) (v : M.Vec) (u : M.sm τ)
    (hu : (u : M.H τ) = kMean M τ e (v τ)) (x : GA D V) : T (Function.update v τ u) x =
      ∫ k, e k * T v (x * elt θ M τ (Formalism.REAL.toMK k)) ∂(Formalism.REAL.muK (M.ε τ)) := by
  obtain ⟨ℓ, hℓ, hl⟩ := hT.cont τ v x
  rw [← hl, hu, ((GlobalTheory.SmoothAverage.kMean_smooth D V S M τ e he _ (v τ).2).2 ℓ hℓ).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have hk := (Formalism.REAL.maximal_compact_facts _ (M.ε τ)).1 _ k.2
  have hw : M.σ τ (Formalism.REAL.toMK k) (v τ) ∈ M.sm τ := (GlobalTheory.MultGelf.mem_sm M τ).2
    (GlobalTheory.SmVec.sigma_mem (M.fr_unit τ) (M.fr_gram τ) (M.ds τ).2.2.1 ((GlobalTheory.MultGelf.mem_sm M τ).1 (v τ).2) hk)
  beta_reduce
  rw [hl ⟨_, hw⟩, hT.equiv τ _ (GlobalTheory.SmVec.conj_mem_UH (M.fr_unit τ) (M.fr_gram τ) hk) v ⟨_, hw⟩
    (congrArg (fun L : M.H τ →L[ℂ] M.H τ => L (v τ)) (GlobalTheory.SmVec.trRep_conj (σ := M.σ τ) (M.fr_unit τ) _)).symm]
  rfl
end GlobalTheory.Chain.IoLift
