-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.exists_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:38:27.23848+00:00
-- url     : https://prove2.me/submissions/6be9c1c3-d8df-4221-967d-34ca30c75384

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_1e.hex_9a.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_zero
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_add
import Theorems.hex_ef.hex_34.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_addP
import Theorems.hex_0e.hex_d3.Thm_GlobalTheory_RowLaw_GaugeDeriv_lg_addP
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_RowLaw_GaugeDeriv_lg_zero
import Theorems.hex_27.hex_12.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_addP
import Theorems.hex_68.hex_56.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_cocycle
import Theorems.hex_45.hex_5d.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_origin
import Theorems.hex_74.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_RawChart_constantCoeff_sg
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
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
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GaugeDeriv
variable {C : Type} [Field C] {V : VF C} {σ τ υ : Type}
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {Y : RawChart C d I κ}
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution (R : RLaw Y V) {ι : Type} (s : Finset ι) (b : ι → κ → MvPowerSeries τ C)
    (hb : ∀ c i, constantCoeff (b c i) = 0) (hbi : ∀ c i, IntS V (b c i)) :
    ∃ P : κ → MvPowerSeries τ C, (∀ i, constantCoeff (P i) = 0) ∧ (∀ i, IntS V (P i)) ∧
      (∀ x, subst P (Y.lg x) = ∑ c ∈ s, subst (b c) (Y.lg x)) ∧
      ∀ v : κ → C, (∀ i, V.Ge 0 (v i)) → IntS V (subst P (Y.sg v) - ∑ c ∈ s, subst (b c) (Y.sg v)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => map_zero _, fun _ => int_zero, fun x => by simpa using lg_zero R x, fun v _ => ?_⟩
    rw [subst_origin (Y.constantCoeff_sg (R.axes 0) v)]
    simpa using int_zero
  | insert c s hc ih =>
    obtain ⟨P, h0, hi, hl, hs⟩ := ih
    refine ⟨addP Y (b c) P, cc_addP R (hb c) h0, int_addP R (hb c) h0 (hbi c) hi, fun x => ?_, fun v hv => ?_⟩
    · rw [lg_addP R (hb c) h0, hl, Finset.sum_insert hc]
    · rw [Finset.sum_insert hc]
      convert int_add (int_cocycle R (hb c) h0 (hbi c) hi hv) (hs v hv) using 1
      ring
end GlobalTheory.RowLaw.GaugeDeriv
