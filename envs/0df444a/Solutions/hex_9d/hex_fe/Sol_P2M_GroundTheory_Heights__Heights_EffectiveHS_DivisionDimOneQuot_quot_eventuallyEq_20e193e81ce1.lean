-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_eventuallyEq_20e193e81ce1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:34:41.230137+00:00
-- url     : https://prove2.me/submissions/00a4f1ce-30fa-4771-b512-8de7249d447c

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_57.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_punctured_neBot_13b9ed2b098e
import Theorems.hex_e8.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_s_mem_efcf46857add
import Theorems.hex_c6.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_alg_11d6625a7af5
import Theorems.hex_46.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_continuousAt_9b24ac37b5c3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) {j : Fin X.A.n} {x₀ : X.U}
    (hx₀j : x₀ ∈ (X.A.chart j).source) {Q : ℂ → ℂ}
    (hQ : AnalyticAt ℂ Q (coordFin1 (X.A.chart (chartIdx X.A x₀) x₀)))
    (hFQ : ∀ᶠ x in 𝓝 x₀, F (chartIdx X.A x₀) x =
        Z.s 0 (chartIdx X.A x₀) x ^ m * Q (coordFin1 (X.A.chart (chartIdx X.A x₀) x)))
    (hne : ∀ᶠ x in 𝓝[≠] x₀, Z.s 0 (chartIdx X.A x₀) x ≠ 0) (hs0 : Z.s 0 j x₀ = 0) :
    quot X (Z.s 0) F m j =ᶠ[𝓝 x₀] locQ X Q j (chartIdx X.A x₀) := by
  have hx₀c : x₀ ∈ (X.A.chart (chartIdx X.A x₀)).source := Classical.choose_spec (X.A.cover x₀)
  generalize chartIdx X.A x₀ = c at hx₀c hQ hFQ hne ⊢
  have hs := s_mem Z
  have hW : ∀ᶠ x in 𝓝 x₀, x ∈ (X.A.chart j).source ∩ (X.A.chart c).source :=
    ((X.A.chart j).open_source.inter (X.A.chart c).open_source).mem_nhds ⟨hx₀j, hx₀c⟩
  have hpunct : ∀ᶠ x in 𝓝[≠] x₀, Z.s 0 j x ≠ 0 ∧
      F j x / Z.s 0 j x ^ m = locQ X Q j c x := by
    filter_upwards [nhdsWithin_le_nhds hW, nhdsWithin_le_nhds hFQ, hne] with x hx h1 h2
    have hg := X.L.ne_zero j c x hx
    have hsj : Z.s 0 j x = X.L.g j c x ^ 1 * Z.s 0 c x := hs.2.1 j c x hx
    have hFj := hF.2.1 j c x hx
    refine ⟨by rw [hsj]; exact mul_ne_zero (pow_ne_zero _ hg) h2, ?_⟩
    rw [hFj, hsj, quot_alg m hg h2, h1, locQ]
    field_simp
  have hcont := locQ_continuousAt Q j c hx₀j hx₀c hQ
  have := punctured_neBot X.A x₀
  have hlim : limUnder (𝓝[≠] x₀) (fun y => F j y / Z.s 0 j y ^ m) = locQ X Q j c x₀ :=
    (Filter.Tendsto.congr' (hpunct.mono fun x hx => hx.2.symm)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)).limUnder_eq
  show ∀ᶠ x in 𝓝 x₀, quot X (Z.s 0) F m j x = locQ X Q j c x
  rw [← nhdsNE_sup_pure, eventually_sup, eventually_pure]
  refine ⟨hpunct.mono fun x hx => ?_, ?_⟩
  · simp only [quot, hx.1, and_false, if_false]
    exact hx.2
  · simp only [quot, hx₀j, hs0, and_self, if_true]
    exact hlim
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
