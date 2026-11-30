-- Prove2me | solution 1 for Auto.aux_rv_complexEndpointEnergy_complexification_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:19:09.708509+00:00
-- url     : https://prove2.me/submissions/3c1fc180-ce4e-4658-89e9-5611e3d5501c

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_0f.hex_f5.Thm_Auto_aux_rv_eLpNorm_complexTwistedAverageAtScale_sub_le_sum
public import Theorems.hex_b8.hex_24.Thm_Auto_aux_rv_ennreal_sq_sum_le_card_mul_sum_sq

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n J : ℕ}
    (t : Fin (J + 1) → ℝ) (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℂ)
    (hint : ∀ ε : Fin n → Fin 2, ∀ j : Fin J, ∀ x : rteRealVector n, ∀ r : Fin 2,
      Integrable (fun s : ℝ ↦
        (scaleKernel (if r = 0 then t j.succ else t j.castSucc) χ s : ℂ) * ∏ i,
          (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)))
    (hmem : ∀ ε : Fin n → Fin 2, ∀ j : Fin J,
      MemLp (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ
          (complexComponent ε f) x -
        Auto.rteTwistedAverageAtScale (t j.castSucc) χ
          (complexComponent ε f) x) 2 volume) :
    complexEndpointEnergy J t χ f ≤
      (Fintype.card (Fin n → Fin 2) : ℝ≥0∞) *
        ∑ ε : Fin n → Fin 2, endpointEnergy J t χ (complexComponent ε f) := by
  unfold complexEndpointEnergy endpointEnergy
  calc
    ∑ j : Fin J, eLpNorm
        (fun x ↦ complexTwistedAverageAtScale (t j.succ) χ f x -
          complexTwistedAverageAtScale (t j.castSucc) χ f x) 2 volume ^ 2 ≤
        ∑ j : Fin J, (∑ ε : Fin n → Fin 2, eLpNorm
          (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ
              (complexComponent ε f) x -
            Auto.rteTwistedAverageAtScale (t j.castSucc) χ
              (complexComponent ε f) x) 2 volume) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left'
        (aux_rv_eLpNorm_complexTwistedAverageAtScale_sub_le_sum
          (t j.succ) (t j.castSucc) χ f (fun ε x r ↦ hint ε j x r)
          (fun ε ↦ hmem ε j)) _
    _ ≤ ∑ j : Fin J, (Fintype.card (Fin n → Fin 2) : ℝ≥0∞) *
        ∑ ε : Fin n → Fin 2, eLpNorm
          (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ
              (complexComponent ε f) x -
            Auto.rteTwistedAverageAtScale (t j.castSucc) χ
              (complexComponent ε f) x) 2 volume ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact aux_rv_ennreal_sq_sum_le_card_mul_sum_sq _
        (fun ε ↦ (hmem ε j).eLpNorm_ne_top)
    _ = (Fintype.card (Fin n → Fin 2) : ℝ≥0∞) *
        ∑ ε : Fin n → Fin 2, ∑ j : Fin J, eLpNorm
          (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ
              (complexComponent ε f) x -
            Auto.rteTwistedAverageAtScale (t j.castSucc) χ
              (complexComponent ε f) x) 2 volume ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
end Auto
