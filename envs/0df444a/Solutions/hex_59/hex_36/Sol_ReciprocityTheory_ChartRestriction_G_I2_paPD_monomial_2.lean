-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.paPD_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:38:25.246506+00:00
-- url     : https://prove2.me/submissions/33e91ca5-98c2-49c0-bab7-42d10dcb0683

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Theorems.hex_9c.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_tm_inj
import Theorems.hex_e8.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_I2_paFact_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (n : ℕ) : ∀ (m : Fin n → ι) (β : ι →₀ ℕ) (a : ℂ),
    MvPolynomial.constantCoeff (paPD n m (MvPolynomial.monomial β a)) =
      if Finsupp.toMultiset β = (List.ofFn m : Multiset ι) then a * paFact β else 0 := by
  induction n with
  | zero =>
    intro m β a
    simp only [paPD, MvPolynomial.constantCoeff_monomial, List.ofFn_zero, Multiset.coe_nil]
    by_cases h : β = 0
    · subst h; simp [paFact]
    · rw [if_neg h, if_neg]
      intro h2; exact h (pa_tm_inj (by rw [h2, Finsupp.toMultiset_zero]))
  | succ n ih =>
    intro m β a
    simp only [paPD, MvPolynomial.pderiv_monomial]
    rw [ih]
    set i := m (Fin.last n)
    have hl : ((List.ofFn m : List ι) : Multiset ι) = (List.ofFn (Fin.init m) : Multiset ι) + {i} := by
      rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add]
      rfl
    rw [hl]
    by_cases hb : β i = 0
    · rw [hb]
      simp only [Nat.cast_zero, mul_zero, zero_mul, ite_self]
      rw [if_neg]
      intro h
      have := congrArg (Multiset.count i) h
      rw [Finsupp.count_toMultiset, hb, Multiset.count_add, Multiset.count_singleton_self] at this
      omega
    · have hb1 : 1 ≤ β i := Nat.one_le_iff_ne_zero.mpr hb
      have hle : Finsupp.single i 1 ≤ β := Finsupp.single_le_iff.mpr hb1
      have hsplit : Finsupp.toMultiset β = Finsupp.toMultiset (β - Finsupp.single i 1) + {i} := by
        conv_lhs => rw [← tsub_add_cancel_of_le hle]
        rw [map_add, Finsupp.toMultiset_single, one_nsmul]
      rw [hsplit]
      by_cases hc : Finsupp.toMultiset (β - Finsupp.single i 1) = (List.ofFn (Fin.init m) : Multiset ι)
      · rw [if_pos hc, if_pos (by rw [hc]), paFact_succ β i hb1]; ring
      · rw [if_neg hc, if_neg (fun h => hc (add_right_cancel h))]
end ReciprocityTheory.ChartRestriction.G.I2
