-- Prove2me | solution 1 for GlobalTheory.HolRead.parAt_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:14.386328+00:00
-- url     : https://prove2.me/submissions/361b537f-040b-4384-93b8-1a3321b7fd1e

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_3d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnfoldingConstantTermsAgreeAtGoodEmbeddings
import Definitions.hex_1d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GamAtOfLawsJ
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_dc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFDOfCuspFiniteClaim
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_13.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDictionaryExistsGoodEmbeddingStatement
import Definitions.hex_58.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompatStatement
import Definitions.hex_90.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanCharacterDetPowerStatement
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterTrivialOnSubgroupStatement
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastWeightPositiveStatement
import Definitions.hex_bf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterTrivialOnLevelStatement
import Definitions.hex_30.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLabelAtUnfoldingStatement
import Definitions.hex_1a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicExtremalNegativeFirstStatement
import Definitions.hex_a7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirstStatement
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodEmbeddingLabelIffStatement
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsIndependentAndSpan
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
namespace GlobalTheory.HolRead
theorem _root_.solution (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau) :
    Formalism.L2.NTheta.holPar _ _ (kapAt (Wc D i) σ ρ) = Formalism.L2.NTheta.holPar (D.R.sigW ((i : ℕ) + 1)).1 (D.R.sigW ((i : ℕ) + 1)).2
      (Formalism.L2.NTheta.kapW (D.hc (lab σ ρ)) _ _) := by
  unfold kapAt
  rw [show (Wc D i).sig (tauE D ρ) = D.R.sigW ((i : ℕ) + 1) from D.sp.W_sigval _ (inR i).1 (inR i).2 _]
end GlobalTheory.HolRead
