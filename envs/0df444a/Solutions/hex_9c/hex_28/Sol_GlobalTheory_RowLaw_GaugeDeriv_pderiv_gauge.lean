-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.pderiv_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:31:59.054665+00:00
-- url     : https://prove2.me/submissions/36879c0e-f71c-4e2e-9a99-f5a39460b4bf

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_ef.hex_f5.Thm_P2M_GlobalTheory_RowLaw_GaugeDeriv_subst_zero__1393311a9232
import Theorems.hex_d4.hex_c7.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_tder
import Theorems.hex_e9.hex_5a.Thm_GlobalTheory_RowLaw_GaugeDeriv_pderiv_subst_eq
import Theorems.hex_3c.hex_39.Thm_GlobalTheory_RowLaw_GaugeDeriv_pr_prop
import Theorems.hex_d1.hex_88.Thm_GlobalTheory_RowLaw_GaugeDeriv_map_pr
import Theorems.hex_75.hex_59.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_second
import Theorems.hex_6d.hex_c7.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_first
import Theorems.hex_5b.hex_39.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_expPt
import Theorems.hex_dc.hex_ce.Thm_GlobalTheory_RowLaw_GaugeDeriv_pderiv_expPt_self
import Theorems.hex_8c.hex_6a.Thm_GlobalTheory_RowLaw_GaugeDeriv_pderiv_expPt_ne
import Theorems.hex_c1.hex_a9.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_invF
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
theorem _root_.solution (R : RLaw Y V) {Θ : WV I → MvPowerSeries (WV I) C} (hΘ0 : ∀ w, constantCoeff (Θ w) = 0)
    {P : Fin 2 → κ → MvPowerSeries (WV I) C} (h0 : ∀ g i, constantCoeff (P g i) = 0) (hi : ∀ g i, IntS V (P g i))
    (hP : ∀ g i, subst Θ (P g i) = Y.expPt g i) {g g' : Fin 2} (hg : g ≠ g') (k : I g') :
    ∃ J, IntS V J ∧ pderiv C (⟨g', k⟩ : WV I) (subst (fun p : Fin 2 × κ => Y.expPt p.1 p.2) Y.h) =
      subst Θ J - subst Θ (subst (P g) (Y.sg (Y.u g' k))) := by
  have hsΘ := hasSubst_of_constantCoeff_zero hΘ0
  have e : (fun p : Fin 2 × κ => Y.expPt p.1 p.2) = pr (Y.expPt 0) (Y.expPt 1) := by
    funext ⟨j, i⟩
    fin_cases j <;> rfl
  have hp := pr_prop (P := fun f => constantCoeff f = 0) (h0 0) (h0 1)
  have hP' : ∀ g, (fun i => subst Θ (P g i)) = Y.expPt g := fun g => funext (hP g)
  rw [e, pderiv_subst_eq (pr_prop (P := fun f => constantCoeff f = 0) (cc_expPt R 0) (cc_expPt R 1)), map_pr]
  have hcase : (g = 0 ∧ g' = 1) ∨ (g = 1 ∧ g' = 0) := by
    clear * - hg
    revert g g'
    decide
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨_, int_second R (h0 0) (h0 1) (hi 0) (hi 1) (R.uint 1 k), ?_⟩
    rw [subst_add hsΘ, subst_tder hp _ hΘ0, map_pr, map_pr, subst_invF R (h0 1) hΘ0, hP', hP',
      pderiv_expPt_self R, pderiv_expPt_ne hg]
    simp only [subst_zero' hΘ0]
    ring
  · refine ⟨_, int_first R (h0 0) (h0 1) (hi 0) (hi 1) (R.uint 0 k), ?_⟩
    rw [subst_add hsΘ, subst_tder hp _ hΘ0, map_pr, map_pr, subst_invF R (h0 0) hΘ0, hP', hP',
      pderiv_expPt_self R, pderiv_expPt_ne hg]
    simp only [subst_zero' hΘ0]
    ring
end GlobalTheory.RowLaw.GaugeDeriv
