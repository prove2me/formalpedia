-- Prove2me | solution 1 for GlobalTheory.RowVal.EndCalc.symm_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:02:44.557466+00:00
-- url     : https://prove2.me/submissions/123d78c4-405b-482c-8567-d4847df5abd5

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_87.hex_13.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieAxes
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Theorems.hex_c9.hex_19.Thm_GlobalTheory_RowVal_EndCalc_pair_cc
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_RowVal_EndCalc_h_cc
import Theorems.hex_2c.hex_72.Thm_GlobalTheory_RowVal_EndCalc_hAt_cc
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_RowVal_EndCalc_subst_hAt
import Theorems.hex_d1.hex_90.Thm_GlobalTheory_RowVal_EndCalc_gp_cc
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2b.hex_7a.Thm_GlobalTheory_RowVal_logInt_subst
import Theorems.hex_aa.hex_bf.Thm_GlobalTheory_RowVal_mem_logInt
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
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowVal GlobalTheory.RowVal.EndCalc
open MvPowerSeries
variable {C : Type} [Field C] {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
  {X : RawChart C d I κ}
variable [CharZero C]
namespace GlobalTheory.RowVal.EndCalc
theorem _root_.solution (H : RLaw X V) {τ : Type} {a b : κ → MvPowerSeries τ C}
    (ha : ∀ s, constantCoeff (a s) = 0) (hb : ∀ s, constantCoeff (b s) = 0)
    (ia : ∀ s, IntS V (a s)) (ib : ∀ s, IntS V (b s)) :
    hAt X b a - hAt X a b ∈ logInt V τ := by
  have hp := pair_cc ha hb
  have hs := hasSubst_of_constantCoeff_zero hp
  have h := logInt_subst hp (fun p => by split_ifs; exacts [ia _, ib _]) (mem_logInt.2 ⟨by
    rw [map_sub, hAt_cc H (gp_cc 1) (gp_cc 0), h_cc H]
    simp, H.sy⟩)
  rw [subst_sub hs, subst_hAt (gp_cc 1) (gp_cc 0) hp] at h
  simp only [gp, subst_X hs] at h
  exact h
end GlobalTheory.RowVal.EndCalc
