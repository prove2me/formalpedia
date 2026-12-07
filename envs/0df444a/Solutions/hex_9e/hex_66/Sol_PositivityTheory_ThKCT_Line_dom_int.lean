-- Prove2me | solution 1 for PositivityTheory.ThKCT.Line.dom_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:00.486071+00:00
-- url     : https://prove2.me/submissions/2ee8b1d0-de78-4f34-8c7d-9a03ddffc628

import Definitions.hex_58.hex_ff.Def_Development_WeilBound_ThetaLifts_SmallCones_NormPiInfSmul
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_ef.hex_6f.Def_Development_WeilBound_ThetaLifts_SmallCones_LineInt
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_20.hex_4b.Thm_GlobalTheory_WeilM_exists_adm_eq_thetaSum_of_locallyCompact
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_06.hex_ff.Thm_PositivityTheory_ThKCT_Ad_pureA_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField.mixedEmbedding
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA PositivityTheory.ThKCT.Ad PositivityTheory.ThKEst
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKCT.Line
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.ThKCT.Line
theorem _root_.solution {M : Model σ X W} {om : Rep σ X W} (hom : ∀ x, ∀ Φ ∈ schA F (Fin n × Fin d), om x Φ ∈ schA F _)
    {𝓕 : Set ((Fin n × Fin d → Af F) → ℂ)} (hD : Dom M om 𝓕) {ι : Type} [Fintype ι] {φ : ι → (Fin n × Fin d → Af F) → ℂ}
    (h1 : ∀ i, φ i ∈ SB _) (h2 : ∀ i, φ i ∈ 𝓕) {α : Type} [MeasurableSpace α] (μ : Measure α) (g : ι → α → SInf F (Fin n × Fin d))
    (t : α → ℝ) (ht0 : ∀ l, 0 ≤ t l)
    (hg : ∀ q : Seminorm ℂ (SInf F (Fin n × Fin d)), Continuous q → ∀ i, Integrable (fun l => q (g i l) * t l) μ) (h : UA σ W.J) :
    ∫⁻ l, (∫⁻ x in M.dom, ‖theta om (∑ i, pureA F (g i l) (φ i)) x h‖ₑ ∂M.μ) * ENNReal.ofReal (t l) ∂μ < ⊤ := by
  choose p k G hp hG hG' hb using fun i => hD _ (h2 i)
  obtain ⟨l₀, -, hl₀⟩ := exists_adm_eq_thetaSum_of_locallyCompact F (Fin n × Fin d)
  refine lt_of_le_of_lt (lintegral_mono (g := fun l => ∑ i, ENNReal.ofReal (p i (g i l) * t l) *
    (ENNReal.ofReal ((ht h : ℝ) ^ k i) * ∫⁻ x in M.dom, G i x ∂M.μ)) fun l => ?_) ?_
  · refine (mul_le_mul_left (lintegral_mono (g := fun x => ∑ i, ENNReal.ofReal (p i (g i l) * (ht h : ℝ) ^ k i) * G i x)
      fun x => ?_) _).trans (le_of_eq ?_)
    · refine le_trans (le_of_eq ?_) ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i (g i l) x h))
      rw [theta, ← hl₀ _ (hom _ _ (Submodule.sum_mem _ fun i _ => pureA_mem _ (h1 i))), map_sum, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hl₀ _ (hom _ _ (pureA_mem _ (h1 i)))
    · rw [lintegral_finsetSum _ fun i _ => (hG i).const_mul _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_const_mul _ (hG i), ENNReal.ofReal_mul (apply_nonneg _ _), ENNReal.ofReal_mul (apply_nonneg _ _)]
      ring
  · rw [lintegral_finsetSum' _ fun i _ => (hg _ (hp i) i).aemeasurable.ennreal_ofReal.mul_const _]
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    have hc := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (ht h : ℝ) ^ k i)) (hG' i)
    rw [lintegral_mul_const' _ _ hc.ne]
    exact ENNReal.mul_lt_top (hg _ (hp i) i).lintegral_lt_top hc
end PositivityTheory.ThKCT.Line
