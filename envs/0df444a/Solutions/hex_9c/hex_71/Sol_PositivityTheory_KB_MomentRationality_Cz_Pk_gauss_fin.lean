-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.gauss_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:55.860172+00:00
-- url     : https://prove2.me/submissions/7a721716-df4b-4df9-a699-12270213ab7c

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_UmatUpper
import Theorems.hex_6b.hex_35.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_gauss_re
import Theorems.hex_eb.hex_10.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_gauss_im

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (R0 : ℝ) : {z : GaussianInt | ‖(z : ℂ)‖ ≤ R0}.Finite := by
  have hfin : (Set.Icc (-⌈R0⌉) ⌈R0⌉ ×ˢ Set.Icc (-⌈R0⌉) ⌈R0⌉ : Set (ℤ × ℤ)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hinj : Set.InjOn (fun z : GaussianInt => (z.re, z.im))
      ((fun z : GaussianInt => (z.re, z.im)) ⁻¹' (Set.Icc (-⌈R0⌉) ⌈R0⌉ ×ˢ Set.Icc (-⌈R0⌉) ⌈R0⌉)) := by
    intro z _ w _ h
    simp only [Prod.mk.injEq] at h
    exact Zsqrtd.ext_iff.mpr ⟨h.1, h.2⟩
  refine (Set.Finite.preimage hinj hfin).subset ?_
  intro z hz
  simp only [Set.mem_setOf_eq] at hz
  have key : ∀ n : ℤ, |(n : ℝ)| ≤ R0 → -⌈R0⌉ ≤ n ∧ n ≤ ⌈R0⌉ := by
    intro n hn
    have h1 := abs_le.mp hn
    have h2 := Int.le_ceil R0
    constructor
    · have : ((-⌈R0⌉ : ℤ) : ℝ) ≤ n := by push_cast; linarith [h1.1]
      exact_mod_cast this
    · have : (n : ℝ) ≤ ((⌈R0⌉ : ℤ) : ℝ) := by linarith [h1.2]
      exact_mod_cast this
  have hre : |(z.re : ℝ)| ≤ R0 := by rw [← gauss_re]; exact (Complex.abs_re_le_norm _).trans hz
  have him : |(z.im : ℝ)| ≤ R0 := by rw [← gauss_im]; exact (Complex.abs_im_le_norm _).trans hz
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  exact ⟨key _ hre, key _ him⟩
end PositivityTheory.KB.MomentRationality.Cz.Pk
