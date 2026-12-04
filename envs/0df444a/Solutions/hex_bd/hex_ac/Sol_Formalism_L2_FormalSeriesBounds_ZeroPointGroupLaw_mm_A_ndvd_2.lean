-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mm_A_ndvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:56:57.353615+00:00
-- url     : https://prove2.me/submissions/70f37007-4a01-47c5-a797-075e2258a153

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_c5.hex_42.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_mms_dA
import Theorems.hex_e5.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_of_natCast_mul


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}
namespace Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
theorem _root_.solution (hF : ∀ i, IntS V (G.F i)) (hA : IntS V A) (hc : IntS V c)
    (hlin : ∀ j : Fin dd, V.MM (MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) A))
    (hfe : ∀ μ, V.MM (MvPowerSeries.coeff μ (cobd G.F A - frobTw V.l c)))
    (μ : Fin 1 × Fin dd →₀ ℕ) (hμ : ¬ ∀ s, V.l ∣ μ s) : V.MM (MvPowerSeries.coeff μ A) := by
  push Not at hμ
  obtain ⟨s, hs⟩ := hμ
  have hpos : 1 ≤ μ s := by
    rcases Nat.eq_zero_or_pos (μ s) with h0 | h0
    · exact absurd (h0 ▸ dvd_zero V.l) hs
    · exact h0
  have hle : Finsupp.single s 1 ≤ μ := by
    intro t
    rw [Finsupp.single_apply]
    split_ifs with ht
    · rw [← ht]; exact hpos
    · exact Nat.zero_le _
  have hs' : s = ((0 : Fin 1), s.2) := Prod.ext (Subsingleton.elim _ _) rfl
  have h := mms_dA G hF hc hlin hfe s.2 (μ - Finsupp.single s 1)
  rw [← hs', MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hle] at h
  have e : ((((μ - Finsupp.single s 1 : Fin 1 × Fin dd →₀ ℕ)) s : ℕ) : C) + 1 = ((μ s : ℕ) : C) := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    push_cast [Nat.cast_sub hpos]
    ring
  rw [e, mul_comm] at h
  exact mm_of_natCast_mul hs (hA μ) h
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
