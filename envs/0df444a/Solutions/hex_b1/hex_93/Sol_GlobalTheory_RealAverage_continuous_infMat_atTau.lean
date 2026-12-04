-- Prove2me | solution 1 for GlobalTheory.RealAverage.continuous_infMat_atTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:03:18.700772+00:00
-- url     : https://prove2.me/submissions/ad5fb14c-db24-4bb1-bf22-a0a0b6e3cecd

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_ab.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSizeRWordNeTopOfLe
import Definitions.hex_78.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactAverageSmoothFamilyClosedUnderDerivativesStatement
import Definitions.hex_b2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSmoothAutomorphicFunctionCompactFamilyAverage
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RealAverage
open GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.RealTranslate
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {τ : D.what₂.Tau}
  {K : Type} [TopologicalSpace K] {κ : K → Matrix (Fin V.rank) (Fin V.rank) ℂ}
namespace GlobalTheory.RealAverage
theorem _root_.solution (hθ : IsInfFam θ) (hκ : Continuous κ) (hU : ∀ k, κ k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ))
    (τ' : D.what₂.Tau) : Continuous fun k => infMat D.sp.cm.sig V.gram (θ τ') (atTau θ V τ (κ k)) := by
  by_cases c : τ' = τ
  · subst c
    exact hκ.congr fun k => ((atTau_spec hθ V τ' (hU k)).2.1).symm
  · exact continuous_const.congr fun k => ((atTau_spec hθ V τ (hU k)).2.2 τ' c).symm
end GlobalTheory.RealAverage
