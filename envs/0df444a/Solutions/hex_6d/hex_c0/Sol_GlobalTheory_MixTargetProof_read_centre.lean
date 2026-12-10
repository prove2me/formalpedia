-- Prove2me | solution 1 for GlobalTheory.MixTargetProof.read_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:14:15.584331+00:00
-- url     : https://prove2.me/submissions/d1792f71-58b0-4138-9cee-33fe87ef128e

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_7d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittSourceProofStatement
import Definitions.hex_b4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPairStatement
import Definitions.hex_da.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenbergStatement
import Definitions.hex_76.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittMixedCoordsConjHermitianAdjointStatement
import Definitions.hex_83.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittTarget
import Theorems.hex_a9.hex_ea.Thm_GlobalTheory_MixTargetProof_cj_smul
import Theorems.hex_f3.hex_c7.Thm_GlobalTheory_MixTargetProof_cj_dagger_inj
import Theorems.hex_b2.hex_77.Thm_GlobalTheory_MixTargetProof_conjAdjoint_cj
import Theorems.hex_27.hex_db.Thm_GlobalTheory_MixTargetProof_conj_psi_neg
import Theorems.hex_d3.hex_09.Thm_GlobalTheory_MixTargetProof_quadratic_form_xi_inverse
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_66.hex_01.Thm_Formalism_MainNotions_BridgeCPX_cj_smul
import Theorems.hex_e7.hex_56.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_cj_smul
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.MixTargetProof
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T T₀ : HSp D} {ρ : ℕ} {d : HypDec T T₀ ρ} {χS : (AE D)ˣ →* Circle}
  {om : Rep S T} {om₀ : Rep S T₀} {μ : Measure (Mx D ρ S.rank)} {𝓕 : Set (Mx D ρ S.rank)}
  {μ' : Measure (Mx D S.rank ρ)} {𝓕' : Set (Mx D S.rank ρ)} {f : WO S T → ℂ}
  (hsw : ∀ (f : WO S T → ℂ) y, d.mixS S ψ μ' 𝓕' (cj (dagger T S) f) (incA D D.host.xi0⁻¹ • y) =
    cj (dagger T₀ S) (d.mixT S ψ μ 𝓕 f y))
  (FS : FormulasS d ψ χS (conjAdjoint om) (conjAdjoint om₀) μ' 𝓕' (cj (dagger T S) f))
include hsw FS
namespace GlobalTheory.MixTargetProof
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hμ : IsCovolOne (ratMx D ρ S.rank) μ 𝓕) (c : skewA D ρ)
    (y : Mx D S.rank ρ) :
    d.mixT S ψ μ 𝓕 (om (1, d.nC c) f) y = ψ (d.qT S c y) • d.mixT S ψ μ 𝓕 f y := by
  apply cj_dagger_inj S T₀
  have h1 : d.mixS S ψ μ' 𝓕' (conjAdjoint om (d.nC c, 1) (cj (dagger T S) f)) (incA D D.host.xi0⁻¹ • y) =
      ψ (d.qS S c (incA D D.host.xi0⁻¹ • y)) • d.mixS S ψ μ' 𝓕' (cj (dagger T S) f) (incA D D.host.xi0⁻¹ • y) :=
    FS.centre c _
  rw [conjAdjoint_cj, hsw, hsw, quadratic_form_xi_inverse hψ d μ 𝓕 hμ] at h1
  rw [cj_smul, ← conj_psi_neg hψ, Complex.conj_conj]
  exact h1
end GlobalTheory.MixTargetProof
