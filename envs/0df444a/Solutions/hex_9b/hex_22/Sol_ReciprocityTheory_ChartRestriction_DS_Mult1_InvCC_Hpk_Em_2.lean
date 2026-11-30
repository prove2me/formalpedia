-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.Hpk_Em
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:51:33.944406+00:00
-- url     : https://prove2.me/submissions/6768f8d1-719f-4613-aab4-ad2c33da5d86

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem solution : Hpk k r * Em k r = Em k r * Hb k := by
  ext i m
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ l, Hpk k r i l * Em k r l m = Hpk k r i (wI k r m) := by
    simp [Em]
  have hR : ∑ l, Em k r i l * Hb k l m = Em k r i m * Hb k m m := by
    rw [Finset.sum_eq_single m]
    · intro l _ hl; simp [Hb, Matrix.diagonal_apply, hl]
    · simp
  rw [hL, hR]
  unfold Hpk Em Hb wI
  simp only [Matrix.diagonal_apply, if_true, Fin.ext_iff, Fin.val_last]
  have hm := m.isLt
  split_ifs <;> first | (exfalso; omega) | norm_num

