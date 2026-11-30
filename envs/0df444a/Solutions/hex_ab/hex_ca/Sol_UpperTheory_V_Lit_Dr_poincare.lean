-- Prove2me | solution 1 for UpperTheory.V.Lit.Dr.poincare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:43.497373+00:00
-- url     : https://prove2.me/submissions/1badbddb-1674-44cb-be10-a0c71a415933

import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_c9.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ParamSmooth
import Definitions.hex_6b.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ParamDeriv
import Definitions.hex_70.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_PoinPt
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_Poincare
import Theorems.hex_5c.hex_9e.Thm_UpperTheory_V_Lit_Dr_paramDeriv
import Theorems.hex_e7.hex_79.Thm_UpperTheory_V_Lit_Dr_paramSmooth
import Theorems.hex_35.hex_ea.Thm_UpperTheory_V_Lit_Dr_poinPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Dr
open Set ContinuousAlternatingMap
open scoped ContDiff
namespace UpperTheory.V.Lit.Dr
theorem _root_.solution :
    Poincare := by
  intro V F _ _ _ _ _ _ Y hY hconv q w hw hd
  rcases Y.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, contDiffOn_empty, fun p hp => hp.elim⟩
  have hseg : ContDiff ℝ ∞ (fun z : V × ℝ => p₀ + z.2 • (z.1 - p₀)) := by fun_prop
  set U : Set (V × ℝ) := (fun z : V × ℝ => p₀ + z.2 • (z.1 - p₀)) ⁻¹' Y with hU
  have hUo : IsOpen U := hY.preimage hseg.continuous
  have hmem : ∀ p ∈ Y, ∀ t ∈ Icc (0 : ℝ) 1, p₀ + t • (p - p₀) ∈ Y :=
    fun p hp t ht => hconv.add_smul_sub_mem hp₀ hp ht
  let Φ : V × ℝ → V [⋀^Fin q]→L[ℝ] F :=
    fun z => z.2 ^ q • (w (p₀ + z.2 • (z.1 - p₀))).curryLeft (z.1 - p₀)
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    have h1 : ContDiffOn ℝ ∞ (fun z : V × ℝ => w (p₀ + z.2 • (z.1 - p₀))) U :=
      hw.comp hseg.contDiffOn fun z hz => hz
    have h2 : ContDiffOn ℝ ∞ (fun z : V × ℝ => (w (p₀ + z.2 • (z.1 - p₀))).curryLeft) U :=
      (curryLeftLI (𝕜 := ℝ) (E := V) (F := F) (n := q)).toContinuousLinearMap.contDiff.comp_contDiffOn h1
    exact (contDiff_snd.pow q).contDiffOn.smul
      (h2.clm_apply (contDiff_fst.sub contDiff_const).contDiffOn)
  refine ⟨fun p => ∫ t in (0 : ℝ)..1, Φ (p, t),
    paramSmooth V _ Y U Φ hY hUo (fun z hz => hmem z.1 hz.1 z.2 hz.2) hΦ, fun p hp => ?_⟩
  obtain ⟨hc, hD⟩ := paramDeriv V _ p U Φ hUo (hmem p hp) hΦ
  have hI := hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  have hI' := ((alternatizeUncurryFinCLM ℝ V F).continuous.comp_continuousOn hc).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) zero_le_one
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => r ^ (q + 1) • w (p₀ + r • (p - p₀)))
      (alternatizeUncurryFinCLM ℝ V F (fderiv ℝ (fun x => Φ (x, t)) p)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hm := hmem p hp t ht
    exact poinPt V F q w p₀ p t
      ((hw.contDiffAt (hY.mem_nhds hm)).differentiableAt (by simp)) (hd _ hm)
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hI'
  rw [(alternatizeUncurryFinCLM ℝ V F).intervalIntegral_comp_comm hI, ← hD.fderiv] at h3
  refine Eq.trans h3 ?_
  simp
end UpperTheory.V.Lit.Dr
