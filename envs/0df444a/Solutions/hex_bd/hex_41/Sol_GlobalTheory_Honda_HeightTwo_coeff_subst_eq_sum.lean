-- Prove2me | solution 1 for GlobalTheory.Honda.HeightTwo.coeff_subst_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:32:19.243965+00:00
-- url     : https://prove2.me/submissions/583c6dcd-db33-4ccc-87f4-91d19b5cb653

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoHondaTypeFirstCoeffNormEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.HeightTwo
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.Honda.HeightTwo
theorem _root_.solution (f g : K⟦X⟧) (hg0 : constantCoeff g = 0) (n : ℕ) :
    coeff n (subst g f) = ∑ d ∈ Finset.range (n + 1), coeff d f * coeff n (g ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg0)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hdn
    apply hd
    obtain ⟨g', rfl⟩ := X_dvd_iff.mpr hg0
    simp only [mul_pow, coeff_X_pow_mul', if_neg (by omega : ¬ d ≤ n), smul_zero]
end GlobalTheory.Honda.HeightTwo
