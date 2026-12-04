-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Orth.rapid_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:12.988707+00:00
-- url     : https://prove2.me/submissions/754f3eb1-a13a-42f9-9d65-f4d7284310ef

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_72.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_RapidBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_AdelicU_one_le_heightGL
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
namespace PositivityTheory.ThKEnd.Orth
theorem _root_.solution {φ : UA σ W.J → ℂ} (hφ : IsRapid (Y := W) φ) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : UA σ W.J → ℝ) (A : ℝ), (∀ γ ∈ ratU σ W.J, ∀ h, T (γ * h) = T h) →
      (∀ h, T h ≤ A * (ht h : ℝ) ^ N) → ∀ h, ‖φ h‖ * T h ≤ max A 0 * K := by
  obtain ⟨C, hC⟩ := hφ.2.2 N
  refine ⟨2 ^ N * max C 0, by positivity, fun T A hi hb h => ?_⟩
  have q1 : 1 ≤ qht h := le_ciInf fun γ => one_le_heightGL F _
  obtain ⟨γ, hγ⟩ := exists_lt_of_ciInf_lt (f := fun γ : ratU σ W.J => ht (γ.1 * h)) (a := 2 * qht h)
    (lt_two_mul_self (zero_lt_one.trans_le q1))
  have h2 : (ht (γ.1 * h) : ℝ) ≤ 2 * qht h := by exact_mod_cast hγ.le
  calc _ ≤ ‖φ h‖ * (max A 0 * (2 * qht h : ℝ) ^ N) := by
        refine mul_le_mul_of_nonneg_left (hi γ γ.2 h ▸ (hb _).trans ?_) (norm_nonneg _)
        gcongr
        exact le_max_left _ _
    _ = max A 0 * (2 ^ N * (‖φ h‖ * (qht h : ℝ) ^ N)) := by ring
    _ ≤ _ := by gcongr; exact (hC h).trans (le_max_left _ _)
end PositivityTheory.ThKEnd.Orth
