-- Prove2me | solution 1 for GlobalTheory.RowLaw.addCvSt_of_rlaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:05:19.061024+00:00
-- url     : https://prove2.me/submissions/8bc0af47-2c95-4faa-87ac-49eaf30af045

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Theorems.hex_3b.hex_34.Thm_GlobalTheory_RowLaw_AddCurve_formalAdd_const
import Theorems.hex_ef.hex_af.Thm_GlobalTheory_RowLaw_AddCurve_lg_addP
import Theorems.hex_31.hex_4e.Thm_GlobalTheory_RowLaw_AddCurve_intS_addP
import Theorems.hex_c4.hex_4c.Thm_GlobalTheory_RowLaw_AddCurve_intS_cocycle
import Theorems.hex_5a.hex_06.Thm_GlobalTheory_RowLaw_AddCurve_intS_iff
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_74.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_RawChart_constantCoeff_sg
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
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
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw
open AddCurve
namespace GlobalTheory.RowLaw
theorem _root_.solution (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)]
    (κ : Type) [Fintype κ] (X : RawChart C d I κ) (h : RLaw X V) : X.AddCvSt V := by
  intro γ γ' hγ hγ'
  have ha : ∀ s, constantCoeff (σ := Unit) (γ s) = 0 := fun s => (hγ s).1
  have hb : ∀ s, constantCoeff (σ := Unit) (γ' s) = 0 := fun s => (hγ' s).1
  have hai : ∀ s, IntS V (σ := Unit) (γ s) := fun s => intS_iff.2 (hγ s).2
  have hbi : ∀ s, IntS V (σ := Unit) (γ' s) := fun s => intS_iff.2 (hγ' s).2
  refine ⟨addP X (τ := Unit) γ γ', fun i => ⟨formalAdd_const h ha hb i, intS_iff.1 (intS_addP h ha hb hai hbi i)⟩,
    fun i => lg_addP h ha hb i, fun v hv => ⟨?_, intS_iff.1 (intS_cocycle h ha hb hai hbi hv)⟩⟩
  have h0 := X.constantCoeff_sg (h.axes 0) v
  show constantCoeff (σ := Unit) (subst (addP X (τ := Unit) γ γ') (X.sg v) - subst γ (X.sg v) - subst γ' (X.sg v)) = 0
  rw [map_sub, map_sub, constantCoeff_subst_zero (formalAdd_const h ha hb) h0, constantCoeff_subst_zero ha h0,
    constantCoeff_subst_zero hb h0]
  simp
end GlobalTheory.RowLaw
