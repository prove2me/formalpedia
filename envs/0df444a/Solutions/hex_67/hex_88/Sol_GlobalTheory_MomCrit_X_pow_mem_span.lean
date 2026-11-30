-- Prove2me | solution 1 for GlobalTheory.MomCrit.X_pow_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:06.075864+00:00
-- url     : https://prove2.me/submissions/b1008e66-4130-42af-9d54-f7d2a15cbb93

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomCrit
theorem _root_.solution (k : ℕ) :
    (Polynomial.X : Polynomial ℂ) ^ k ∈ Submodule.span ℂ (Set.range fun j => descPochhammer ℂ j) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hd : descPochhammer ℂ k - Polynomial.X ^ k ∈ Polynomial.degreeLT ℂ k := by
      rw [Polynomial.mem_degreeLT]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have h1 := monic_descPochhammer ℂ k
        have h2 : (descPochhammer ℂ k).degree = k := by
          rw [Polynomial.degree_eq_natDegree h1.ne_zero, descPochhammer_natDegree]
        calc _ < (descPochhammer ℂ k).degree :=
              Polynomial.degree_sub_lt (by rw [h2, Polynomial.degree_X_pow]) h1.ne_zero
                (by rw [h1.leadingCoeff, Polynomial.leadingCoeff_X_pow])
          _ = k := h2
    rw [Polynomial.degreeLT_eq_span_X_pow] at hd
    have hle : Submodule.span ℂ ↑(Finset.image (fun n => (Polynomial.X : Polynomial ℂ) ^ n) (Finset.range k)) ≤
        Submodule.span ℂ (Set.range fun j => descPochhammer ℂ j) := by
      rw [Submodule.span_le]
      intro p hp
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      exact ih j hj
    have := Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self (f := fun j => descPochhammer ℂ j) k)) (hle hd)
    simpa using this
end GlobalTheory.MomCrit
