-- Prove2me | solution 2 for RiskEU.OOSUVar.eq_IA49
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T08:06:31.845173+00:00
-- url     : https://prove2.me/submissions/0f40f0ca-f302-496a-a83f-23cbdbe9b525

import Mathlib
import Definitions.hex_17.hex_74.Def_RiskEU_OOSUVar_Setting
import Theorems.hex_77.hex_43.Thm_KanCombine_Optimal_eq_A11
import Theorems.hex_d8.hex_c7.Thm_KanCombine_Optimal_eq_A12
import Theorems.hex_15.hex_d9.Thm_KanCombine_Optimal_eq_A13

/-! (IA49): `ŵ*(κ) = ŵ_g + c ŵ_z` with `c = κ/γ`, and `Σ` is symmetric, so
`ŵ*(κ)ᵀΣŵ*(κ) = ŵ_gᵀΣŵ_g + 2c ŵ_gᵀΣŵ_z + c² ŵ_zᵀΣŵ_z`. Taking expectations with (A11), (A13)
and (A12) of Kan et al. (`h = T`) gives the stated formula. -/

open MeasureTheory ProbabilityTheory Matrix RiskEU.OOSUVar KanCombine.Optimal

theorem solution {N T : ℕ} (M : Market N) (hM : M.Standing T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : Fin T → Ω → EuclideanSpace ℝ (Fin N)) (hr : M.IsGaussianSample P r)
    (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => M.oosVar κ (sampleData r ω)) P ∧
    ∫ ω, M.oosVar κ (sampleData r ω) ∂P =
      M.sigmaG2 * (((T : ℝ) - 2) / ((T : ℝ) - N - 1)) +
        κ ^ 2 / M.gamma ^ 2 * ((T : ℝ) * ((T : ℝ) - 2) * ((N : ℝ) - 1 + T * M.psi2) /
          (((T : ℝ) - N) * ((T : ℝ) - N - 1) * ((T : ℝ) - N - 3))) := by
  obtain ⟨hN, hT, hS, hγ⟩ := hM
  have hK : KanStanding M T := ⟨hN, by omega, hS, hγ⟩
  obtain ⟨hi11, he11⟩ := eq_A11 M hK P r hr
  obtain ⟨hi12, he12⟩ := eq_A12 M hK P r hr
  obtain ⟨hi13, he13⟩ := eq_A13 M hK P r hr
  have hSym : M.Sigmaᵀ = M.Sigma := by
    have := hS.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set c := κ / M.gamma
  have hpt : (fun ω => M.oosVar κ (sampleData r ω)) = fun ω =>
      sigGt2 M (sampleData r ω) + 2 * c * sigGZt M (sampleData r ω) +
        c ^ 2 * sigZt2 M (sampleData r ω) := by
    funext ω
    set g := wHatG (sampleData r ω)
    set z := wHatZ (sampleData r ω)
    have hw : M.wShrink κ (sampleData r ω) = g + c • z := by
      simp only [Market.wShrink, Market.wHatMV, g, z, c, smul_add, smul_smul]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
    have hzg : z ⬝ᵥ (M.Sigma *ᵥ g) = g ⬝ᵥ (M.Sigma *ᵥ z) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSym, dotProduct_comm]
    simp only [Market.oosVar, hw, sigGt2, sigGZt, sigZt2, mulVec_add, mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hzg]
    ring
  rw [hpt]
  have hA : Integrable (fun ω => sigGt2 M (sampleData r ω) + 2 * c * sigGZt M (sampleData r ω)) P :=
    hi11.add (hi13.const_mul _)
  have hB : Integrable (fun ω => c ^ 2 * sigZt2 M (sampleData r ω)) P := hi12.const_mul _
  refine ⟨hA.add hB, ?_⟩
  have hTr : (N : ℝ) + 7 < T := by exact_mod_cast hT
  rw [integral_add hA hB, integral_add hi11 (hi13.const_mul _), integral_const_mul, integral_const_mul,
    he11, he12, he13]
  have h1 : (T : ℝ) - N - 1 ≠ 0 := by linarith
  simp only [c, div_pow]
  field_simp
  ring
