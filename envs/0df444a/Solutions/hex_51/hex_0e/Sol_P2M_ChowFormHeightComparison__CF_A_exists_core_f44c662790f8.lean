-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_exists_core_f44c662790f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:09:08.6959+00:00
-- url     : https://prove2.me/submissions/14c08025-7532-4ff0-ba38-97b1e5536565

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_4f.hex_6b.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_3917f1320904
import Theorems.hex_cd.hex_b4.Thm_P2M_ChowFormHeightComparison__CF_A_isHomog_pr_f85c33c676f8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (W : Ideal (MvPolynomial (Fin m) R)) [W.IsPrime] :
    ∃ W' : Ideal (MvPolynomial (Fin m) R), W'.IsPrime ∧ IsHomogIdeal W' ∧ W' ≤ W ∧
      ∀ g, (∀ d, homogeneousComponent d g ∈ W) → g ∈ W' := by
  have e (g : MvPolynomial (Fin m) R) :
      eval₂Hom ((Ideal.Quotient.mk W).comp C) (fun j => Ideal.Quotient.mk W (X j)) g = Ideal.Quotient.mk W g := by
    refine RingHom.congr_fun (f := eval₂Hom _ _) (MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_) g
    · simp
    · simp
  have h (g : MvPolynomial (Fin m) R) :
      g ∈ pr ((Ideal.Quotient.mk W).comp C) (fun j => Ideal.Quotient.mk W (X j)) ⊥ ↔
        ∀ d, homogeneousComponent d g ∈ W := by
    simp only [mem_pr, e, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨_, isPrime_pr ⊥, isHomog_pr _, fun g hg => ?_, fun g => (h g).2⟩
  rw [← g.sum_homogeneousComponent]
  exact W.sum_mem fun d _ => (h g).1 hg d
end ChowFormHeightComparison₂.CF.A
