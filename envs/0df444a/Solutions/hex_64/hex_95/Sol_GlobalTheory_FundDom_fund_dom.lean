-- Prove2me | solution 1 for GlobalTheory.FundDom.fund_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:04:45.164412+00:00
-- url     : https://prove2.me/submissions/79325518-0329-4fdf-bb59-dfc677f454ad

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Theorems.hex_97.hex_73.Thm_GlobalTheory_FundDom_per_add
import Theorems.hex_f2.hex_e2.Thm_GlobalTheory_FundDom_per_flatOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FundDom
namespace GlobalTheory.FundDom
theorem _root_.solution : ∀ {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ), (A.map Complex.im).det ≠ 0 →
    ∀ z : Fin g → ℂ, ∃ x ∈ Set.Icc (0 : Fl g) 1, ∃ l ∈ stdLat g, z = per A x + per A l := by
  intro g A hA z
  set y := flatOf A z
  refine ⟨fun i => Int.fract (y i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩,
    fun i => ((⌊y i⌋ : ℤ) : ℝ), ?_, ?_⟩
  · have : (fun i => ((⌊y i⌋ : ℤ) : ℝ)) = ∑ i, (⌊y i⌋ : ℤ) • Pi.basisFun ℝ (Fin g ⊕ Fin g) i := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  · rw [← per_add]
    have : (fun i => Int.fract (y i)) + (fun i => ((⌊y i⌋ : ℤ) : ℝ)) = y := by
      ext i; simp [Int.fract_add_floor]
    rw [this, per_flatOf A hA]
end GlobalTheory.FundDom
