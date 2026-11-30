-- Prove2me | solution 2 for RiskEU.OOSUVar.eq_IA60
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T08:06:30.611448+00:00
-- url     : https://prove2.me/submissions/6d62b154-d485-4e35-8f4c-20938a75593c

import Mathlib
import Definitions.hex_17.hex_74.Def_RiskEU_OOSUVar_Setting
import Theorems.hex_50.hex_13.Thm_KanCombine_Optimal_eq_A9
import Theorems.hex_fa.hex_30.Thm_KanCombine_Optimal_eq_A10

/-! (IA60): `ŵ*(κ) = ŵ_g + (κ/γ) ŵ_z`, so `E[ŵ*(κ)ᵀµ] = E[ŵ_gᵀµ] + (κ/γ) E[ŵ_zᵀµ]`, which is
(A9) plus `κ/γ` times (A10) of Kan et al. with `h = T`. -/

open MeasureTheory ProbabilityTheory Matrix RiskEU.OOSUVar KanCombine.Optimal

theorem solution {N T : ℕ} (M : Market N) (hM : M.Standing T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : Fin T → Ω → EuclideanSpace ℝ (Fin N)) (hr : M.IsGaussianSample P r)
    (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => M.oosMean κ (sampleData r ω)) P ∧
    ∫ ω, M.oosMean κ (sampleData r ω) ∂P =
      M.muG + κ / M.gamma * ((T : ℝ) * M.psi2 / ((T : ℝ) - N - 1)) := by
  obtain ⟨hN, hT, hS, hγ⟩ := hM
  have hK : KanStanding M T := ⟨hN, by omega, hS, hγ⟩
  obtain ⟨hi9, he9⟩ := eq_A9 M hK P r hr
  obtain ⟨hi10, he10⟩ := eq_A10 M hK P r hr
  have hpt : (fun ω => M.oosMean κ (sampleData r ω)) =
      fun ω => muGt M (sampleData r ω) + κ / M.gamma * muZt M (sampleData r ω) := by
    funext ω
    simp only [Market.oosMean, Market.wShrink, Market.wHatMV, muGt, muZt, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    ring
  rw [hpt]
  refine ⟨hi9.add (hi10.const_mul _), ?_⟩
  rw [integral_add hi9 (hi10.const_mul _), integral_const_mul, he9, he10]
