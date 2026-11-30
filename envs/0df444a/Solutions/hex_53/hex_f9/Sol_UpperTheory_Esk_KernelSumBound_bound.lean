-- Prove2me | solution 1 for UpperTheory.Esk.KernelSumBound.bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:48:19.804125+00:00
-- url     : https://prove2.me/submissions/d080cc8b-35b4-4be7-a386-b16e8d99d13f

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_04.hex_4c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSumBoundedProof
import Theorems.hex_95.hex_1d.Thm_UpperTheory_Esk_KernelSumBound_Kap_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelSumBound
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι]
namespace UpperTheory.Esk.KernelSumBound
theorem _root_.solution (D : Dat F I Gf) (k : I → ℕ) (a : ι → Gf) (C₀ : ℝ)
    (hk : ∀ (γ : PG F) (y : D.Y), ‖D.kk k a γ y‖ ≤ C₀ * Kap k y.2 (γ • y.2 : D.Xs))
    (hsupp : ∀ (γ : PG F) (ω : D.Om), D.Te a γ.out (D.rep ω) ≠ 0 →
      ∃ i, γ • ω = ((D.rep ω * a i : Gf) : Gf ⧸ D.H))
    (y : D.Y) (B : ℝ)
    (hB : ∀ ω' : D.Om, ∑' γ : {γ : PG F // γ • y.1 = ω'},
      ENNReal.ofReal (Kap k y.2 (γ.1 • y.2 : D.Xs)) ≤ ENNReal.ofReal B) :
    ∑' γ : PG F, ‖D.kk k a γ y‖ₑ ≤ Fintype.card ι * (ENNReal.ofReal C₀ * ENNReal.ofReal B) := by
  classical
  have hpt : ∀ γ : PG F, ‖D.kk k a γ y‖ₑ ≤ ∑ i, Set.indicator {γ : PG F | γ • y.1 = ((D.rep y.1 * a i : Gf) : Gf ⧸ D.H)}
          (fun γ => ENNReal.ofReal C₀ * ENNReal.ofReal (Kap k y.2 (γ • y.2 : D.Xs))) γ := by
    intro γ
    by_cases h0 : D.Te a γ.out (D.rep y.1) = 0
    · have hz : D.kk k a γ y = 0 := by
        simp only [Dat.kk, Dat.kt, h0, zero_mul]
      rw [hz, enorm_zero]
      exact zero_le
    · obtain ⟨i, hi⟩ := hsupp γ y.1 h0
      calc ‖D.kk k a γ y‖ₑ = ENNReal.ofReal ‖D.kk k a γ y‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (C₀ * Kap k y.2 (γ • y.2 : D.Xs)) := ENNReal.ofReal_le_ofReal (hk γ y)
        _ = ENNReal.ofReal C₀ * ENNReal.ofReal (Kap k y.2 (γ • y.2 : D.Xs)) :=
            ENNReal.ofReal_mul' (Kap_nonneg k _ _)
        _ = Set.indicator {γ : PG F | γ • y.1 = ((D.rep y.1 * a i : Gf) : Gf ⧸ D.H)}
          (fun γ => ENNReal.ofReal C₀ * ENNReal.ofReal (Kap k y.2 (γ • y.2 : D.Xs))) γ :=
            (Set.indicator_of_mem
              (show γ ∈ {γ : PG F | γ • y.1 = ((D.rep y.1 * a i : Gf) : Gf ⧸ D.H)} from hi)
              (fun γ => ENNReal.ofReal C₀ * ENNReal.ofReal (Kap k y.2 (γ • y.2 : D.Xs)))).symm
        _ ≤ _ := Finset.single_le_sum
            (f := fun j => Set.indicator {γ : PG F | γ • y.1 = ((D.rep y.1 * a j : Gf) : Gf ⧸ D.H)}
          (fun γ => ENNReal.ofReal C₀ * ENNReal.ofReal (Kap k y.2 (γ • y.2 : D.Xs))) γ)
            (fun _ _ => zero_le) (Finset.mem_univ i)
  have hsub : ∀ i : ι, ∑' γ : PG F, Set.indicator {γ : PG F | γ • y.1 = ((D.rep y.1 * a i : Gf) : Gf ⧸ D.H)}
          (fun γ => ENNReal.ofReal C₀ * ENNReal.ofReal (Kap k y.2 (γ • y.2 : D.Xs))) γ ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal B := by
    intro i
    rw [← tsum_subtype, ENNReal.tsum_mul_left]
    gcongr
    exact hB ((D.rep y.1 * a i : Gf) : Gf ⧸ D.H)
  calc ∑' γ : PG F, ‖D.kk k a γ y‖ₑ
      ≤ ∑' γ : PG F, ∑ i, Set.indicator {γ : PG F | γ • y.1 = ((D.rep y.1 * a i : Gf) : Gf ⧸ D.H)}
          (fun γ => ENNReal.ofReal C₀ * ENNReal.ofReal (Kap k y.2 (γ • y.2 : D.Xs))) γ := ENNReal.tsum_le_tsum hpt
    _ = ∑ i, ∑' γ : PG F, Set.indicator {γ : PG F | γ • y.1 = ((D.rep y.1 * a i : Gf) : Gf ⧸ D.H)}
          (fun γ => ENNReal.ofReal C₀ * ENNReal.ofReal (Kap k y.2 (γ • y.2 : D.Xs))) γ :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ _i : ι, ENNReal.ofReal C₀ * ENNReal.ofReal B := Finset.sum_le_sum fun i _ => hsub i
    _ = Fintype.card ι * (ENNReal.ofReal C₀ * ENNReal.ofReal B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end UpperTheory.Esk.KernelSumBound
