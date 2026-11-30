-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.jmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:46:05.118999+00:00
-- url     : https://prove2.me/submissions/bd3964b6-9735-46e7-bd06-f91d9deb0ce7

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_39.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AlongCvSmul
import Theorems.hex_3d.hex_da.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_ee_zero
import Theorems.hex_fe.hex_14.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_eq_ee
import Theorems.hex_20.hex_df.Thm_Formalism_L2_FormalSeriesBounds_ValuationNonnegativity_mm_sum
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_mm_mul_ge
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
open MaximalIdealCongruence MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution {V : VF C} {f g : MvPowerSeries (Fin 2) C} {N : ℕ} (hf : ∀ i j, i ≤ N → V.MM (coeff (ee i j) f))
    (hg : IntS V g) (i j : ℕ) (h : i ≤ N) : V.MM (coeff (ee i j) (f * g)) := by
  rw [MvPowerSeries.coeff_mul]
  refine mm_sum _ _ ?_
  rintro ⟨p, q⟩ hpq
  have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
  have e1 : p 0 + q 0 = i := by
    have := DFunLike.congr_fun e 0
    simpa [ee_zero] using this
  show V.MM (coeff p f * coeff q g)
  have : V.MM (coeff p f) := by rw [eq_ee p]; exact hf _ _ (by omega)
  exact mm_mul_ge this (hg q)
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
