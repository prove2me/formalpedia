-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.exists_inv_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:01:11.458263+00:00
-- url     : https://prove2.me/submissions/d52a0d95-76b2-4c3b-b47b-bb892b6823fd

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Theorems.hex_ae.hex_f2.Thm_PositivityTheory_HtPt_Rb_f_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution {p f : ℕ} {v : Valuation C NNReal} (hv : v.Integers R)
    (hp : v (p : C) < 1) (hc : Fintype.card F = p ^ f) :
    (Fintype.card Fˣ : C) ≠ 0 ∧ ∃ w : R, algebraMap R C w = (Fintype.card Fˣ : C)⁻¹ := by
  have hf := f_ne_zero (F := F) hc
  have h1 : 1 ≤ p ^ f := hc ▸ Fintype.card_pos
  have hcard : (Fintype.card Fˣ : C) = (p : C) ^ f - 1 := by
    rw [Fintype.card_units, hc, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have hlt : v ((p : C) ^ f) < v (1 : C) := by
    rw [map_pow, map_one]
    exact pow_lt_one₀ zero_le hp hf
  have hval : v (Fintype.card Fˣ : C) = 1 := by
    rw [hcard, Valuation.map_sub_eq_of_lt_right _ hlt, map_one]
  have h0 : (Fintype.card Fˣ : C) ≠ 0 := fun h => by simp [h] at hval
  refine ⟨h0, hv.exists_of_le_one ?_⟩
  rw [map_inv₀, hval, inv_one]
end PositivityTheory.HtPt.Rb
