-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr.N_inv_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:05:54.247194+00:00
-- url     : https://prove2.me/submissions/5c4013d0-13f5-4edb-831e-c8fa7c9ae228

import Definitions.hex_b1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCharA
import Definitions.hex_b1.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCharB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr
theorem _root_.solution (m n : Mat k r) (hm : m ∈ Nset k r) (hnm : n * m = 1) :
    ∀ (j : ℕ) (hj : j < r) (i : Fin (2 * r + k + 1)), j ≤ i.val →
      n i (eI k r ⟨j, hj⟩) = if i = eI k r ⟨j, hj⟩ then 1 else 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj i hji
    have hm2 := hm.2.1
    have h1 : (n * m) i (eI k r ⟨j, hj⟩) = if i = eI k r ⟨j, hj⟩ then 1 else 0 := by
      rw [hnm, Matrix.one_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single (eI k r ⟨j, hj⟩)] at h1
    · rw [hm2 ⟨j, hj⟩ (eI k r ⟨j, hj⟩) (le_refl _), if_pos rfl, mul_one] at h1
      exact h1
    · intro l _ hl
      by_cases hlj : j ≤ l.val
      · rw [hm2 ⟨j, hj⟩ l hlj, if_neg hl, mul_zero]
      · have hl' : l.val < r := by omega
        have hel : eI k r ⟨l.val, hl'⟩ = l := Fin.ext rfl
        have hil := ih l.val (by omega) hl' i (by omega)
        rw [hel, if_neg (show ¬ i = l from fun h => by subst h; omega)] at hil
        rw [hil, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr
