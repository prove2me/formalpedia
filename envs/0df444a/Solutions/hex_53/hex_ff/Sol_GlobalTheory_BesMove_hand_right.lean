-- Prove2me | solution 1 for GlobalTheory.BesMove.hand_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:55:07.905269+00:00
-- url     : https://prove2.me/submissions/ace61f37-fd66-49a9-bcfb-c03609ad0ef3

import Mathlib
import Definitions.hex_07.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepIntegrandBesselPeriodInvariantProof
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_8f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTensorRuleOrthogonalSumSourceStatement
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_45.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatBFSource
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_fc.hex_5b.Thm_GlobalTheory_Desc_weil_data_descend
import Theorems.hex_65.hex_fd.Thm_GlobalTheory_FinPl_HandInvPf_handFB_smul_om
import Theorems.hex_1a.hex_7f.Thm_GlobalTheory_FinPl_HandInvPf_om_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_SplitWeil_om_mul
import Theorems.hex_cd.hex_95.Thm_GlobalTheory_T_flatSchwartz_targetUnipotent_conj_besselCharacter
import Theorems.hex_d5.hex_49.Thm_GlobalTheory_T_jacobiToBesselFlat_intertwines_weilAction
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_12.hex_96.Thm_GlobalTheory_UnipMean_om_mul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.FinPl.HandInvPf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesMove
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.BesMove
theorem _root_.solution {σ : ℕ} {B : BesLev D (σ + 1)} {J : JacLev D (σ + 1)} {B' : BesLev D σ} (s₁ : StepBF ψ B J)
    (s₂ : StepFB ψ J B') (l : Link B B'.L B'.ζ) (vL : VolM D B'.L.rank J.W₀.rank) (Φ₁ : WO B.V J.W → ℂ) {Φ₂ : WO J.W B'.V → ℂ}
    (hΦ₂ : IsThetaFunO ψ J.W B'.V Φ₂) (φ : GA D B.A → ℂ) (g : GA D B.V) (h₁ : GA D J.W) (h₂ : GA D B'.V)
    {n : GA D B'.V} (hn : n ∈ flagN B'.d) (a : GA D B'.A) :
    Chain.hand s₁ s₂ l vL Φ₁ Φ₂ φ g h₁ (n * embA B'.d B'.o a * h₂) =
      star (psiBes ψ B'.d 1 (vecB B'.o B'.ζ) n) • rTrans a (Chain.hand s₁ s₂ l vL Φ₁ Φ₂ φ g h₁ h₂) := by
  have hD : Descent D := GlobalTheory.Desc.weil_data_descend D
  have hΨ₂ := s₂.weil.om_pres (h₁, h₂) Φ₂ hΦ₂
  have e : flatFB s₂ (s₂.om (h₁, n * embA B'.d B'.o a * h₂) Φ₂) = star (psiBes ψ B'.d 1 (vecB B'.o B'.ζ) n) •
      s₂.om₀ (1, B'.o.emb (a, 1)) (flatFB s₂ (s₂.om (h₁, h₂) Φ₂)) := by
    have c := GlobalTheory.T.jacobiToBesselFlat_intertwines_weilAction D hD ψ σ J B' s₂ _ hΨ₂ 1 a
    rw [map_one] at c
    rw [← c, ← GlobalTheory.T.flatSchwartz_targetUnipotent_conj_besselCharacter D hD ψ σ J B' s₂ _ (s₂.weil.om_pres _ _ hΨ₂) n hn, ← om_mul, ← om_mul, one_mul, one_mul]
  unfold Chain.hand
  rw [e, handFB_smul_om]
end GlobalTheory.BesMove
