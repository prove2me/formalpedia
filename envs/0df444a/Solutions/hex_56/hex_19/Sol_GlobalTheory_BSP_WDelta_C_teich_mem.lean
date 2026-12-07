-- Prove2me | solution 1 for GlobalTheory.BSP.WDelta.C_teich_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:26:38.72193+00:00
-- url     : https://prove2.me/submissions/506189fc-3526-4ef4-a92b-57f9e43f3a47

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaAddSubMemPowStatement
import Definitions.hex_ce.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorff
import Theorems.hex_fa.hex_b2.Thm_P2M_GlobalTheory_BSP_WDelta___pow_pow_6a9df7482391
import Theorems.hex_e5.hex_13.Thm_GlobalTheory_BSP_WDelta_eq_zero_of_mem_pow
import Theorems.hex_b3.hex_b6.Thm_GlobalTheory_BSP_WDelta_teich_eq_pow
import Theorems.hex_64.hex_27.Thm_GlobalTheory_BSP_WDelta_deltaS_C_teich
import Theorems.hex_78.hex_fc.Thm_P2M_GlobalTheory_BSP_mem__Locus_f10841b18cbc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDelta
variable {l : ℕ} {A : Type} [CommRing A]
variable (l) (a : ℕ) [hl : Fact l.Prime] [NeZero a]
variable {l a}
namespace GlobalTheory.BSP.WDelta
theorem _root_.solution {C : Type} [CommRing C] (DC : Delta l C) {J : Ideal C} (hl : (l : C) ∈ J)
    (hJ : IsHausdorff J C) (σ : (Wq l a)⟦X⟧ →+* C) (x : Fq l a) :
    PowerSeries.C (WittVector.teichmuller l x) ∈ δLocus (deltaS l a) DC σ := by
  rw [mem_δLocus, deltaS_C_teich, map_zero]
  refine (eq_zero_of_mem_pow hJ fun n => ?_).symm
  obtain ⟨y, hy⟩ := teich_eq_pow l a n x
  rw [hy, map_pow, map_pow]
  exact Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem J).2 hl) n (δ_pow_pow DC _ n)
end GlobalTheory.BSP.WDelta
