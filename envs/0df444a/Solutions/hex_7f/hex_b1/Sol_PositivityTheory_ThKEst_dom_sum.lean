-- Prove2me | solution 1 for PositivityTheory.ThKEst.dom_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:52:27.53512+00:00
-- url     : https://prove2.me/submissions/d2a02cc2-1291-4c0f-9573-9678faa1f564

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Theorems.hex_c1.hex_73.Thm_PositivityTheory_ThKEst_pureA_mem
import Theorems.hex_6b.hex_7a.Thm_PositivityTheory_ThKEst_theta_sum
import Theorems.hex_86.hex_24.Thm_PositivityTheory_ThKEst_dom_facts
import Theorems.hex_86.hex_23.Thm_PositivityTheory_ThKEst_exists_common
import Theorems.hex_84.hex_38.Thm_P2M_PositivityTheory_ThKEst_one_le_ht__e1359fd84e61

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
theorem _root_.solution (hB : ThetaBasic) (hp : IsPair B M χX χW om r s r' s') {𝓕} (hD : Dom M om 𝓕) {m : ℕ}
    (f : Fin m → SInf F (Fin n × Fin d)) (φ : Fin m → (Fin n × Fin d → Af F) → ℂ) (hφ : ∀ i, φ i ∈ 𝓕) (hsb : ∀ i, φ i ∈ SB _) :
    M.Conv om (∑ i, pureA F (f i) (φ i)) ∧
    (∃ (C : ℝ) (k : ℕ), ∀ h, ∫ g in M.dom, ‖theta om (∑ i, pureA F (f i) (φ i)) g h‖ ∂M.μ ≤ C * (ht h : ℝ) ^ k) ∧
    ∀ h, M.I om (∑ i, pureA F (f i) (φ i)) h = ∑ i, M.I om (pureA F (f i) (φ i)) h := by
  have hmem : ∀ i, pureA F (f i) (φ i) ∈ schA F (Fin n × Fin d) := fun i => pureA_mem (f i) (hsb i)
  have hfac := fun i => dom_facts hB hp hD (hφ i) (hsb i)
  have hconv : ∀ i, M.Conv om (pureA F (f i) (φ i)) := fun i => ((hfac i).1 (f i)).1
  have hsum : ∀ g h, theta om (∑ i, pureA F (f i) (φ i)) g h = ∑ i, theta om (pureA F (f i) (φ i)) g h :=
    fun g h => theta_sum hp Finset.univ hmem g h
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · have e : (fun g => theta om (∑ i, pureA F (f i) (φ i)) g h) =
        fun g => ∑ i, theta om (pureA F (f i) (φ i)) g h := funext fun g => hsum g h
    show IntegrableOn (fun g => theta om (∑ i, pureA F (f i) (φ i)) g h) M.dom M.μ
    rw [e]
    exact integrable_finset_sum _ fun i _ => hconv i h
  · obtain ⟨C, k, hCk⟩ := exists_common (fun h : UA σ W.J => (ht h : ℝ)) (fun h => one_le_ht' h) id
      (fun i h => ∫ g in M.dom, ‖theta om (pureA F (f i) (φ i)) g h‖ ∂M.μ) (fun i => ((hfac i).1 (f i)).2)
    refine ⟨C, k, fun h => le_trans ?_ (hCk h)⟩
    calc ∫ g in M.dom, ‖theta om (∑ i, pureA F (f i) (φ i)) g h‖ ∂M.μ
        ≤ ∫ g in M.dom, ∑ i, ‖theta om (pureA F (f i) (φ i)) g h‖ ∂M.μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => norm_nonneg _)
            (integrable_finset_sum _ fun i _ => (hconv i h).norm) (Filter.Eventually.of_forall fun g => ?_)
          show ‖theta om (∑ i, pureA F (f i) (φ i)) g h‖ ≤ ∑ i, ‖theta om (pureA F (f i) (φ i)) g h‖
          rw [hsum]
          exact norm_sum_le _ _
      _ = ∑ i, ∫ g in M.dom, ‖theta om (pureA F (f i) (φ i)) g h‖ ∂M.μ :=
          integral_finset_sum _ fun i _ => (hconv i h).norm
  · show ∫ g in M.dom, theta om (∑ i, pureA F (f i) (φ i)) g h ∂M.μ =
      ∑ i, ∫ g in M.dom, theta om (pureA F (f i) (φ i)) g h ∂M.μ
    simp_rw [hsum]
    exact integral_finset_sum _ fun i _ => hconv i h
end PositivityTheory.ThKEst
