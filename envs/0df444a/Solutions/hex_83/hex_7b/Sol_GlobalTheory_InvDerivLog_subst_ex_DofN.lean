-- Prove2me | solution 1 for GlobalTheory.InvDerivLog.subst_ex_DofN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:37.812362+00:00
-- url     : https://prove2.me/submissions/4ef331ce-db19-4efe-a516-6da29b46853d

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_InvariantDerivationsConstantInLogCoordinates
import Theorems.hex_f0.hex_74.Thm_GlobalTheory_InvDerivLog_pderiv_substPointsPowerSeries_one
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_InvDerivLog_sb_mul
import Theorems.hex_75.hex_53.Thm_GlobalTheory_InvDerivLog_sb_sum
import Theorems.hex_80.hex_33.Thm_GlobalTheory_InvDerivLog_sb_zero
import Theorems.hex_e5.hex_5e.Thm_GlobalTheory_InvDerivLog_sb_C
import Theorems.hex_3b.hex_f9.Thm_GlobalTheory_InvDerivLog_zc_zero
import Theorems.hex_e1.hex_46.Thm_GlobalTheory_InvDerivLog_zc_ex
import Theorems.hex_54.hex_34.Thm_GlobalTheory_InvDerivLog_inv_field_ex
import Theorems.hex_47.hex_87.Thm_Formalism_G_LogCR_pderiv_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_RowLawSquare_FK_self
import Theorems.hex_ae.hex_bf.Thm_GlobalTheory_RowLawSquare_substPointsPowerSeries_eval_two
import Theorems.hex_31.hex_5b.Thm_GlobalTheory_RowLawSquare_subst_singlePointUncurry
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_pt
import Theorems.hex_86.hex_eb.Thm_P2M_GlobalTheory_RowLawSquare_sb_pt__081ed428b3ec
import Theorems.hex_52.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_subst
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
open GlobalTheory GlobalTheory.InvDerivLog
open MvPowerSeries GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.TB.LogPf
variable {C : Type} [Field C] {dd : ℕ} {τ : Type}
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd)
namespace GlobalTheory.InvDerivLog
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ) (Y : FBChart C V O dd) (n : ℕ) (W : Type) [Fintype W] (Z : Fin n × Fin dd → MvPowerSeries W C), (∀ s, MvPowerSeries.constantCoeff (Z s) = 0) → ∀ (b : Fin n) (u : Fin dd → C) (co : W → C), (∀ (b' : Fin n) (j : Fin dd), ∑ w, co w • MvPowerSeries.pderiv C w (Z (b', j)) = if b' = b then MvPowerSeries.C (u j) else 0) → ∀ G : PS C n dd, MvPowerSeries.subst (fun s : Fin n × Fin dd => MvPowerSeries.subst (fun j : Fin dd => Z (s.1, j)) (un1 (Y.ex s.2))) (DofN (Y.B.FK C) b u G) = ∑ w, co w • MvPowerSeries.pderiv C w (MvPowerSeries.subst (fun s : Fin n × Fin dd => MvPowerSeries.subst (fun j : Fin dd => Z (s.1, j)) (un1 (Y.ex s.2))) G) := by
  classical
  intro C _ _ V O _ _ dd Y n W _ Z hZ b u co hco G
  have hz : ∀ b' : Fin n, Zc (fun j => Z (b', j)) := fun b' j => hZ _
  let E : Fin n → Fin dd → MvPowerSeries W C := fun b' x => sb ![fun j => Z (b', j)] (Y.ex x)
  have hE : ∀ b', Zc (E b') := fun b' => zc_ex Y (hz b')
  have eE : (fun s : Fin n × Fin dd => subst (fun j : Fin dd => Z (s.1, j)) (un1 (Y.ex s.2))) =
      fun s => E s.1 s.2 := by
    funext s
    rw [subst_singlePointUncurry (hz s.1)]
    show _ = sb _ _
    unfold sb
    congr 1
    funext ⟨j, i⟩
    fin_cases j
    rfl
  rw [eE]
  show sb E _ = ∑ w, co w • pderiv C w (sb E G)
  have hD : ∀ (b' : Fin n) (j : Fin dd), ∑ w, co w • pderiv C w (E b' j) = if b' = b then
      ∑ i, MvPowerSeries.C (u i) * sb ![fun j => Z (b, j)] (pderiv C ((0 : Fin 1), i) (Y.ex j)) else 0 := by
    intro b' j
    simp only [E, pderiv_substPointsPowerSeries_one (hz b'), Finset.smul_sum, ← mul_smul_comm]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hco]
    split_ifs with h
    · subst h
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp
  have hR : ∑ w, co w • pderiv C w (sb E G) =
      ∑ p : Fin n × Fin dd, sb E (pderiv C p G) * ∑ w, co w • pderiv C w (E p.1 p.2) := by
    unfold sb
    simp only [pderiv_subst (a := fun p : Fin n × Fin dd => E p.1 p.2) (fun p => hE p.1 p.2), Finset.smul_sum,
      ← mul_smul_comm, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hR, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · unfold DofN
    rw [sb_sum hE]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD, if_pos rfl, sb_mul hE, mul_comm, sb_sum hE]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sb_mul hE, sb_C, substPointsPowerSeries_eval_two hE (zc_pt b) zc_zero, sb_pt' hE, FK_self, ← inv_field_ex Y (hz b)]
    have : (fun i : Fin dd => sb E ((0 : Pt C n dd) i)) = 0 := funext fun _ => sb_zero hE
    rw [this]
  · intro b' _ h
    simp [hD, h]
  · simp
end GlobalTheory.InvDerivLog
