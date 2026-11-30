-- Prove2me | solution 1 for GlobalTheory.ActionLimit.act_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:34.529681+00:00
-- url     : https://prove2.me/submissions/a91fc5ec-8cda-4a4e-af89-ff8143ea5522

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_15.hex_99.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffEv
import Definitions.hex_39.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ActionConvergesLadicCauchyAndStar
import Theorems.hex_2d.hex_2d.Thm_GlobalTheory_ActionLimit_Low_mono
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_ActionLimit_low_zero
import Theorems.hex_42.hex_a6.Thm_GlobalTheory_ActionLimit_exists_low
import Theorems.hex_70.hex_9b.Thm_GlobalTheory_ActionLimit_Low_l_pow
import Theorems.hex_da.hex_cd.Thm_GlobalTheory_ActionLimit_logAct_const
import Theorems.hex_80.hex_4f.Thm_GlobalTheory_ActionLimit_act_eq
import Theorems.hex_b6.hex_2b.Thm_GlobalTheory_ActionLimit_low_comp1_sub
import Theorems.hex_c4.hex_b6.Thm_GlobalTheory_ActionLimit_exists_low_logAct
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ActionLimit
open MvPowerSeries GlobalTheory.GaugeAdjoint
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd)
namespace GlobalTheory.ActionLimit
theorem _root_.solution (D N : ℕ) : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (y : O) i,
    Low V D N (Y.B.A.act ((V.l : O) ^ n * y) i - Y.B.A.act 0 i) := by
  obtain ⟨c, hc⟩ := exists_low_logAct Y D
  obtain ⟨c', hc'⟩ := exists_low V D Y.ex
  obtain ⟨n0, hn0⟩ := exists_nat_ge (max (-c) (N - c - c'))
  refine ⟨n0, fun n hn y i => ?_⟩
  have hn' : (n0 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := le_max_left (-c) (N - c - c')
  have h2 := le_max_right (-c) (N - c - c')
  have hL : ∀ j, Low V D (n + c) (logAct Y ((V.l : O) ^ n * y) j) := fun j => by
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul]
    exact (hc y j).l_pow n
  rw [act_eq, act_eq Y 0]
  refine (low_comp1_sub (w := n + c) (logAct_const Y _) (logAct_const Y _) (fun j => ?_) hc' i).mono
    (by linarith)
  rw [map_zero]
  exact ⟨(hL j).mono (by linarith), low_zero _ _, by simpa using hL j⟩
end GlobalTheory.ActionLimit
