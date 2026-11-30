-- Prove2me | solution 1 for GlobalTheory.SchwartzFormIntegral.form_integral_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:06:38.12139+00:00
-- url     : https://prove2.me/submissions/e651f758-863f-4c48-881c-0b2b67f0dfd5

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds
import Theorems.hex_e2.hex_3f.Thm_GlobalTheory_SchwartzFormIntegral_norm_embLin_le
import Theorems.hex_9c.hex_02.Thm_GlobalTheory_SchwartzFormIntegral_embLin_injective
import Theorems.hex_89.hex_6f.Thm_GlobalTheory_SchwartzFormIntegral_exists_factor
import Theorems.hex_82.hex_56.Thm_GlobalTheory_SchwartzFormIntegral_exists_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwartzFormIntegral
open scoped BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
namespace GlobalTheory.SchwartzFormIntegral
theorem _root_.solution : ∀ {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (ν : Measure S) (f : S → SchwartzMap D ℂ)
    (F : SchwartzMap D ℂ),
    Continuous f →
    (∀ m n : ℕ, ∃ c : S → ℝ, Integrable c ν ∧ ∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) →
    (∀ (n : ℕ) (x : D), iteratedFDeriv ℝ n F x = ∫ s, iteratedFDeriv ℝ n (f s) x ∂ν) →
    ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, T F = ∫ s, T (f s) ∂ν := by
  intro D S _ _ _ _ _ _ ν f F hf hc hF T
  obtain ⟨N, C, hC⟩ := exists_bound T
  obtain ⟨T', hT'⟩ := exists_factor (embLin N) (embLin_injective N) T.toLinearMap C hC
  choose c hc1 hc2 using hc
  haveI : SecondCountableTopologyEither S (Target D N) := ⟨Or.inl inferInstance⟩
  have hint : Integrable (fun s => emb N (f s)) ν := by
    refine Integrable.mono' (g := fun s => ∑ m ∈ Finset.range (N + 1),
      ∑ n ∈ Finset.range (N + 1), c m n s) ?_
      ((emb N).continuous.comp hf).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    · exact integrable_finset_sum _ fun m _ => integrable_finset_sum _ fun n _ => hc1 m n
    · refine (norm_embLin_le N (f s)).trans ?_
      exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hc2 m n s
  have hE : emb N F = ∫ s, emb N (f s) ∂ν := by
    funext m n
    ext x : 1
    let L : Target D N →L[ℂ] ContinuousMultilinearMap ℝ (fun _ : Fin (n : ℕ) => D) ℂ :=
      (BoundedContinuousFunction.evalCLM ℂ x).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun n : Fin (N + 1) =>
            D →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin (n : ℕ) => D) ℂ) n).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => (n : Fin (N + 1)) →
            D →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin (n : ℕ) => D) ℂ) m))
    have h1 := L.integral_comp_comm hint
    change _ = L _
    rw [← h1]
    change (‖x‖ ^ (m : ℕ)) • iteratedFDeriv ℝ n F x =
      ∫ s, (‖x‖ ^ (m : ℕ)) • iteratedFDeriv ℝ n (f s) x ∂ν
    rw [integral_smul, hF]
  calc T F = T' (emb N F) := (hT' F).symm
    _ = ∫ s, T' (emb N (f s)) ∂ν := by rw [hE, T'.integral_comp_comm hint]
    _ = ∫ s, T (f s) ∂ν := by
      congr 1
      funext s
      exact hT' (f s)
end GlobalTheory.SchwartzFormIntegral
