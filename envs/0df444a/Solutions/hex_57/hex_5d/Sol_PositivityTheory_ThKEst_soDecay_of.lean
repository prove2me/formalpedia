-- Prove2me | solution 1 for PositivityTheory.ThKEst.soDecay_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:56.868563+00:00
-- url     : https://prove2.me/submissions/b384a26b-4db3-411b-804d-0beebb27d51c

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Theorems.hex_c1.hex_73.Thm_PositivityTheory_ThKEst_pureA_mem
import Theorems.hex_6b.hex_7a.Thm_PositivityTheory_ThKEst_theta_sum
import Theorems.hex_86.hex_23.Thm_PositivityTheory_ThKEst_exists_common
import Theorems.hex_84.hex_38.Thm_P2M_PositivityTheory_ThKEst_one_le_ht__e1359fd84e61
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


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
namespace PositivityTheory.ThKEst
theorem _root_.solution (hS : SoSemi) (hF : SoFin) : SoDecay := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hp Φ hΦ N
  obtain ⟨hSo, -, -, -⟩ := hF F E σ B n d X W M χX χW om r s r' s' hp
  obtain ⟨m, f, φ, hφ, rfl⟩ := hSo Φ hΦ
  have hb : ∀ i, ∃ (C : ℝ) (k : ℕ), ∀ y : UA σ X.J × UA σ W.J,
      ‖theta om (pureA F (f i) (φ i)) y.1 y.2‖ * (qht y.1 : ℝ) ^ N ≤ C * (fun h : UA σ W.J => (ht h : ℝ)) y.2 ^ k := by
    intro i
    obtain ⟨p, k, -, hpk⟩ := hS F E σ B n d X W M χX χW om r s r' s' hp (φ i) (hφ i) N
    exact ⟨p (f i), k, fun y => hpk (f i) y.1 y.2⟩
  obtain ⟨C, k, hCk⟩ := exists_common (fun h : UA σ W.J => (ht h : ℝ)) (fun h => one_le_ht' h) Prod.snd
    (fun i y => ‖theta om (pureA F (f i) (φ i)) y.1 y.2‖ * (qht y.1 : ℝ) ^ N) hb
  refine ⟨C, k, fun g h => ?_⟩
  have hmem : ∀ i, pureA F (f i) (φ i) ∈ schA F (Fin n × Fin d) := fun i => pureA_mem (f i) (hφ i).1
  rw [theta_sum hp Finset.univ hmem]
  calc ‖∑ i, theta om (pureA F (f i) (φ i)) g h‖ * (qht g : ℝ) ^ N
      ≤ (∑ i, ‖theta om (pureA F (f i) (φ i)) g h‖) * (qht g : ℝ) ^ N :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ i, ‖theta om (pureA F (f i) (φ i)) g h‖ * (qht g : ℝ) ^ N := Finset.sum_mul _ _ _
    _ ≤ C * (ht h : ℝ) ^ k := hCk (g, h)
end PositivityTheory.ThKEst
