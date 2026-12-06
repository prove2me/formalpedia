-- Prove2me | solution 2 for GlobalTheory.BSP.WDiv.Div.lmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:44:06.627533+00:00
-- url     : https://prove2.me/submissions/edbcae33-83e7-46a1-9441-6811be97590d

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOnePropertiesStatement
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
import Theorems.hex_98.hex_56.Thm_GlobalTheory_BSP_WDiv_lpow_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDiv
variable (l : ℕ) {R : Type} [CommRing R] (ρ : ℝ≥0) (E : R⟦X⟧) (e : ℕ)
variable {l ρ E e}
namespace GlobalTheory.BSP.WDiv
namespace Div
theorem _root_.solution (hl : 0 < l) {t : ℝ} {y} (h : Div l ρ E e t y) (a c : ℕ) :
    Div l ρ E e ((l : ℝ) ^ c / (l : ℝ) ^ a * t)
      (algebraMap R⟦X⟧ _ ((l : R⟦X⟧) ^ a) * IsLocalization.Away.invSelf (l : R⟦X⟧) ^ c * y) := by
  obtain ⟨q, hq, d, hd, rfl⟩ := h
  refine ⟨_, mul_mem_ball _ _ _ (by positivity) (lpow_mem hl _ _ a c) hq, _,
    fun i => mul_mem_ball _ _ _ (by positivity) (lpow_mem hl _ _ a c) (hd i), ?_⟩
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, preMap_alg, map_pow (preMap l (0 : R) 1 (X : R⟦X⟧) ρ C), preMap_inv, map_pow C,
      map_natCast]
    ring
end Div
end GlobalTheory.BSP.WDiv
