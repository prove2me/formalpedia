-- Prove2me | solution 1 for GlobalTheory.CurvInterp.interp_gram_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:54:36.327721+00:00
-- url     : https://prove2.me/submissions/b53df814-155c-455e-a304-250241ab4947

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_08.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionStatementHoldsStatement
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_34.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBoundStatement
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPosStatement
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAtStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSncStatement
import Definitions.hex_a4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSncPullbackSmoothStatement
import Definitions.hex_5d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponentStatement
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_20.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorBoundaryPotentialsExistStatement
import Definitions.hex_7b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifferenceStatement
import Definitions.hex_e5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransferStatement
import Definitions.hex_0e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlagStatement
import Definitions.hex_95.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGoodStatement
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootGeneratorsGenerateAdaptedStatement
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratesChartEstimateStatement
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalOfGoodEmbeddingStatement
import Definitions.hex_6f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBoundStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_aa.hex_28.Thm_GlobalTheory_ShFam_EigMet_dualGram_interp_gram
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_ShFam_EigMet_interp_gram
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
open Filter Topology
open scoped ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms GlobalTheory.GradedNorm
namespace GlobalTheory.CurvInterp
theorem _root_.solution {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s)
    {σ : κ.c.F →+* ℂ} (R : ℝ) (y : CxPts (genStr s.T.Z) σ) (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (τ : D.what₂.Tau)
    (a : ℝ) (hw : x.wt σ R y = a) :
    ((x.eigMetAt σ (some R)).gram y g (DV.tauEmb D τ))ᵀ = ((1 - a : ℝ) : ℂ) • ((x.eigMet σ).gram y g (DV.tauEmb D τ))ᵀ +
      (a : ℂ) • ((x.hodge σ).gram y g (DV.tauEmb D τ))ᵀ ∧
    dualRev ((x.eigMetAt σ (some R)).gram y g (conjEmb (DV.tauEmb D τ)))ᵀ =
      ((1 - a : ℝ) : ℂ) • dualRev ((x.eigMet σ).gram y g (conjEmb (DV.tauEmb D τ)))ᵀ +
        (a : ℂ) • dualRev ((x.hodge σ).gram y g (conjEmb (DV.tauEmb D τ)))ᵀ := by
  subst hw
  constructor
  · rw [ToroidalCompactificationData.eigMetAt, EigMet.interp_gram _ (A.cm τ), mix, transpose_add, transpose_smul, transpose_smul]
  · have e := EigMet.dualGram_interp_gram (hs := x.wt_mem R) (G₀ := x.eigMet σ) (G := x.hodge σ) g
      (GlobalTheory.RootSum.conj_tau_ne τ)
    have e2 : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), dualRev Mᵀ = (GlobalTheory.LieMet.dualGram M)ᵀ.submatrix Fin.rev Fin.rev :=
      fun M => by rw [dualRev, GlobalTheory.HermFrame.dualGram, GlobalTheory.LieMet.dualGram, ← transpose_nonsing_inv]
    rw [ToroidalCompactificationData.eigMetAt, e2, e, e2, e2, mix, transpose_add, transpose_smul, transpose_smul]
    rfl
end GlobalTheory.CurvInterp
