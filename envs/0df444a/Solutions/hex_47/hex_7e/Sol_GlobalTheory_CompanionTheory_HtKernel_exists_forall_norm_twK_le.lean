-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.exists_forall_norm_twK_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:11:11.907488+00:00
-- url     : https://prove2.me/submissions/1bdac74c-ee05-4e59-a78d-710bbe422372

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
import Theorems.hex_72.hex_71.Thm_GlobalTheory_CompanionTheory_HtKernel_continuous_twK
import Theorems.hex_21.hex_fe.Thm_GlobalTheory_CompanionTheory_HtKernel_twK_gam_mul
import Theorems.hex_ae.hex_23.Thm_GlobalTheory_CompanionTheory_HtKernel_norm_twK_le
import Theorems.hex_c1.hex_78.Thm_GlobalTheory_CompanionTheory_HtKernel_isCompact_normOne_height_le
import Theorems.hex_ff.hex_f2.Thm_GlobalTheory_CompanionTheory_HtKernel_ell_normCC
import Theorems.hex_02.hex_05.Thm_GlobalTheory_CompanionTheory_HtKernel_exists_height_bound
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution (G2h : G2) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    (σ : E ≃ₐ[F] E) (hσ : ∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) (n : ℕ) (hn : 0 < n)
    (μ : Measure (G1 E n)) [μ.IsHaarMeasure] (θ : Twist μ) (hθ : IsGalTwist σ θ) (f : CC E n) (hf : Ell σ f) :
    ∃ B : ℝ, ∀ x, ‖twK θ f x‖ ≤ B := by
  obtain ⟨C, c, hG⟩ := G2h F E σ hσ n hn
  obtain ⟨Y, hY1, hY⟩ := exists_height_bound E n (normCC f)
  have hker := hG μ θ hθ (normCC f) Y hY1 hY (ell_normCC σ hf)
  set Z := C * Y ^ c + 1 with hZ
  obtain ⟨B, hB⟩ := (isCompact_normOne_height_le E n Z).exists_bound_of_continuousOn
    (continuous_twK E n μ θ (normCC f)).continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  refine (norm_twK_le E n μ θ f x).trans ?_
  by_cases h0 : twK θ (normCC f) x = 0
  · rw [h0, norm_zero]; exact le_max_right _ _
  have hq := hker x h0
  have : ∃ γ : Gam E n, AutomorphicForm.height (((γ : G1 E n) * x : G1 E n) : AdelicGLn.AdelicGL E n) < C * Y ^ c + 1 := by
    refine exists_lt_of_ciInf_lt (lt_of_le_of_lt hq (lt_add_one _))
  obtain ⟨γ, hγ⟩ := this
  rw [← twK_gam_mul E n μ θ (normCC f) γ x γ.2]
  exact (hB _ hγ.le).trans (le_max_left _ _)
end GlobalTheory.CompanionTheory.HtKernel
