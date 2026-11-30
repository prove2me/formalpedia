-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Inh.ht_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:41.751248+00:00
-- url     : https://prove2.me/submissions/5571bc35-8656-4577-a24a-0e2ee0c8eb20

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Inh
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Inh
theorem _root_.solution : 0 < (flatFs F).ht := by
  have h : ∀ σ : F →+* ℂ, Real.log ((flatFs F).κ σ) < 0 := fun σ => by
    refine Real.log_neg ((flatFs F).κ_pos σ) (inv_lt_one_of_one_lt₀ ?_)
    rw [Real.lt_sqrt zero_le_one, one_pow]
    obtain ⟨i⟩ := (RingOfIntegers.basis F).index_nonempty
    have hi : pt F ⟨(), some i⟩ ≠ 0 := by
      simpa [pt, intPt] using (RingOfIntegers.basis F).ne_zero i
    have := Finset.single_lt_sum (s := Finset.univ) (f := fun p => ‖σ (pt F p)‖ ^ 2) (i := ⟨(), none⟩)
      (j := ⟨(), some i⟩) (by simp) (Finset.mem_univ _) (Finset.mem_univ _)
      (by have : σ (pt F ⟨(), some i⟩) ≠ 0 := by simpa using hi
          positivity) (fun _ _ _ => by positivity)
    simpa [pt_none] using this
  unfold FlatHerm.ht meanEmb
  rw [neg_pos]
  exact div_neg_of_neg_of_pos (Finset.sum_neg (fun σ _ => h σ) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Module.finrank_pos)
end GlobalTheory.CompanionTheory.Ar.Flat.Inh
