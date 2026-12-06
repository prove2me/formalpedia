-- Prove2me | solution 2 for PositivityTheory.ThKEst.Sq.sqInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:00.88881+00:00
-- url     : https://prove2.me/submissions/b0ee07b3-5af9-4e15-a2fd-081cab66b005

import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_32.hex_7c.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableOfLatticeTorus
import Theorems.hex_b6.hex_16.Thm_PositivityTheory_ThKEst_Sq_polData_le
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.ThKEst.Sq
theorem _root_.solution (hT : TriplePair) (h1 : SquareIntegrableWeilRange) (h2 : SquareIntegrableSiegelSet) : SqInt := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hTr μ 𝓕 hμ h𝓕
  obtain ⟨p1, p2, p3⟩ := hT F E σ B a a' G X om om' hTr
  have g1 := hTr.geo.lt
  have g2 := hTr.geo.aBig
  exact ⟨fun Φ hΦ => h1 F E σ B _ _ _ _ _ _ _ om _ _ _ _ p1 (Or.inl p3) (Or.inr (by omega)) μ 𝓕 hμ h𝓕 Φ
      (polData_le hTr.geo.hM hΦ),
    fun Φ hΦ => h2 F E σ B _ _ _ _ _ _ _ om' _ _ _ _ p2 (by omega) ⟨G.p + G.q, by omega, by omega, g2⟩ μ 𝓕 hμ h𝓕 Φ hΦ.2⟩
end PositivityTheory.ThKEst.Sq
