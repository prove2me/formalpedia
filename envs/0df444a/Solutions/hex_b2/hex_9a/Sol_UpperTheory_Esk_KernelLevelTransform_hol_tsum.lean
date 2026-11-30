-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.hol_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:35:18.953826+00:00
-- url     : https://prove2.me/submissions/e50897fb-e8d1-4fb5-ac56-704ed1dedaf1

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_b6.hex_2f.Thm_UpperTheory_Esk_KernelLevelTransform_extendHalfPlane_coe_point

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution {ι : Type} (f : ι → P → ℂ) (hf : ∀ i, Hol1 (f i))
    (hloc : ∀ t₀ : P, ∃ U : Set P, IsOpen U ∧ t₀ ∈ U ∧ ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ t ∈ U, ‖f i t‖ ≤ u i) :
    Hol1 fun t => ∑' i, f i t := by
  intro t₀ ht₀
  have ht₀' : t₀.im ≠ 0 := ht₀
  obtain ⟨U, hU, hmem, u, hu, hb⟩ := hloc ⟨t₀, ht₀'⟩
  have hPo : IsOpen {t : ℂ | t.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  set V : Set ℂ := (fun s : P => s.1) '' U with hVdef
  have hV : IsOpen V := hPo.isOpenMap_subtype_val U hU
  have hVsub : V ⊆ {t : ℂ | t.im ≠ 0} := by
    rintro _ ⟨s, -, rfl⟩
    exact s.2
  have hd : DifferentiableOn ℂ (fun t => ∑' i, ext1 (f i) t) V :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun i => (hf i).mono hVsub) hV (by
      rintro i _ ⟨s, hs, rfl⟩
      rw [extendHalfPlane_coe_point]
      exact hb i s hs)
  have hin : t₀ ∈ V := ⟨⟨t₀, ht₀'⟩, hmem, rfl⟩
  have heq : ext1 (fun t => ∑' i, f i t) =ᶠ[𝓝 t₀] fun t => ∑' i, ext1 (f i) t := by
    filter_upwards [hV.mem_nhds hin] with t ht
    obtain ⟨s, -, rfl⟩ := ht
    simp only [extendHalfPlane_coe_point]
  exact ((hd.differentiableAt (hV.mem_nhds hin)).congr_of_eventuallyEq heq).differentiableWithinAt
end UpperTheory.Esk.KernelLevelTransform
