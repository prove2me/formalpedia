-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:18:20.992045+00:00
-- url     : https://prove2.me/submissions/febaf919-3022-426f-986a-a41817f5c3af

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Theorems.hex_ad.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_emb_one
import Theorems.hex_2c.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_emb_form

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
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
theorem _root_.solution {a : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (h : aᴴ * Hb k * a = Hb k) : embWb k r a ∈ GV k r := by
  show (embWb k r a)ᴴ * Hpk k r * embWb k r a = Hpk k r
  have h1 := emb_form (k := k) (r := r) 1
  rw [emb_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] at h1
  rw [emb_form, h, ← h1]
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
