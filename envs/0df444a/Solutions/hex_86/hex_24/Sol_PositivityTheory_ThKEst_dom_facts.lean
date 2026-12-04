-- Prove2me | solution 1 for PositivityTheory.ThKEst.dom_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:43:54.989151+00:00
-- url     : https://prove2.me/submissions/0b2565d8-0d67-4cac-8367-b200763095ee

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Theorems.hex_c1.hex_73.Thm_PositivityTheory_ThKEst_pureA_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
namespace PositivityTheory.ThKEst
theorem _root_.solution (hB : ThetaBasic) (hp : IsPair B M χX χW om r s r' s') {𝓕} (hD : Dom M om 𝓕) {φ} (hφ : φ ∈ 𝓕)
    (hsb : φ ∈ SB _) :
    (∀ f : SInf F (Fin n × Fin d), M.Conv om (pureA F f φ) ∧
      ∃ (C : ℝ) (k : ℕ), ∀ h, ∫ g in M.dom, ‖theta om (pureA F f φ) g h‖ ∂M.μ ≤ C * (ht h : ℝ) ^ k) ∧
    ∀ h, Continuous fun f : SInf F (Fin n × Fin d) => M.I om (pureA F f φ) h := by
  obtain ⟨p, k, G, hpc, hGm, hGi, hbd⟩ := hD φ hφ
  have hmem : ∀ f : SInf F (Fin n × Fin d), pureA F f φ ∈ schA F (Fin n × Fin d) := fun f => pureA_mem f hsb
  obtain ⟨hth, hcf⟩ := hB F E σ B n d X W M χX χW om r s r' s' hp
  have : OpensMeasurableSpace (UA σ X.J) := ⟨le_rfl⟩
  have hGfin : ∀ᵐ g ∂(M.μ.restrict M.dom), G g < ⊤ := ae_lt_top hGm hGi.ne
  have hGint : Integrable (fun g => (G g).toReal) (M.μ.restrict M.dom) :=
    integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hGi.ne
  have hmeas : ∀ (f : SInf F (Fin n × Fin d)) (h : UA σ W.J),
      AEStronglyMeasurable (fun g => theta om (pureA F f φ) g h) (M.μ.restrict M.dom) :=
    fun f h => ((hth _ (hmem f)).1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hnb : ∀ (f : SInf F (Fin n × Fin d)) (h : UA σ W.J), ∀ᵐ g ∂(M.μ.restrict M.dom),
      ‖theta om (pureA F f φ) g h‖ ≤ p f * (ht h : ℝ) ^ k * (G g).toReal := by
    intro f h
    filter_upwards [hGfin] with g hg
    have h1 := hbd f g h
    have h2 : 0 ≤ p f * (ht h : ℝ) ^ k := mul_nonneg (apply_nonneg p f) (by positivity)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.ne) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal h2] at h3
  refine ⟨fun f => ⟨fun h => ?_, p f * (∫ g in M.dom, (G g).toReal ∂M.μ), k, fun h => ?_⟩, fun h => ?_⟩
  · exact Integrable.mono' (hGint.const_mul (p f * (ht h : ℝ) ^ k)) (hmeas f h) (hnb f h)
  · calc ∫ g in M.dom, ‖theta om (pureA F f φ) g h‖ ∂M.μ
        ≤ ∫ g in M.dom, p f * (ht h : ℝ) ^ k * (G g).toReal ∂M.μ :=
          integral_mono_ae ((Integrable.mono' (hGint.const_mul _) (hmeas f h) (hnb f h)).norm)
            (hGint.const_mul _) (hnb f h)
      _ = p f * (∫ g in M.dom, (G g).toReal ∂M.μ) * (ht h : ℝ) ^ k := by
          rw [integral_const_mul]
          ring
  · rw [continuous_iff_continuousAt]
    intro f₀
    show ContinuousAt (fun f : SInf F (Fin n × Fin d) => ∫ g in M.dom, theta om (pureA F f φ) g h ∂M.μ) f₀
    have hev : ∀ᶠ f in 𝓝 f₀, p f < p f₀ + 1 := (hpc.tendsto f₀).eventually (gt_mem_nhds (lt_add_one _))
    apply continuousAt_of_dominated (bound := fun g => (p f₀ + 1) * (ht h : ℝ) ^ k * (G g).toReal)
    · exact Filter.Eventually.of_forall fun f => hmeas f h
    · filter_upwards [hev] with f hf
      filter_upwards [hnb f h] with g hg
      exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf.le (by positivity))
        ENNReal.toReal_nonneg)
    · exact hGint.const_mul _
    · exact Filter.Eventually.of_forall fun g => (hcf φ hsb g h).continuousAt
end PositivityTheory.ThKEst
