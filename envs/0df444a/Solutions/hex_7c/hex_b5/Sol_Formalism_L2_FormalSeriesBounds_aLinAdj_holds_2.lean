-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.aLinAdj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:17:48.05384+00:00
-- url     : https://prove2.me/submissions/21cfa9bc-2a56-4cf7-86fd-83f076f2d455

import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_60.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_LinearPartUnitFrobenius
import Theorems.hex_51.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_eval_single_comp
import Theorems.hex_6e.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_mulL_comm
import Theorems.hex_a0.hex_32.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_aLin_eq
import Theorems.hex_eb.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_intS_zl
import Theorems.hex_a6.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_linear_part_unit_frobenius
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_37.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_mulL_int
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_69.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_FirstVanishing_intS_cv
import Theorems.hex_e5.hex_97.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_add
import Theorems.hex_03.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_sub
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_85.hex_13.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_sum
import Theorems.hex_99.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_l_mul
import Theorems.hex_2d.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_sub
import Theorems.hex_2f.hex_7a.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_cc_sgP
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_c8.hex_29.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_C
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_3b.hex_48.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_subst
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_1c.hex_20.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_LowMM_mul_int
import Theorems.hex_fe.hex_47.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_coeff_l_frob
import Theorems.hex_6b.hex_a7.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_coeff_lt_frob
import Theorems.hex_2e.hex_96.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_coeff_one_subst_curve
import Theorems.hex_cb.hex_bd.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointCongruence_lowMM_subst
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_11.hex_df.Thm_Formalism_L2_FormalSeriesBounds_constant_zero_first_zero_self
import Theorems.hex_8a.hex_68.Thm_Formalism_L2_FormalSeriesBounds_eval_single_eq_subst
import Theorems.hex_19.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_first_unit_series_integral
import Theorems.hex_60.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_linear_part_first_unit
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_bb.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_mulLFrob_holds
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_9a.hex_bb.Thm_P2M_Formalism_L2_FormalSeriesBounds_coeffX__1aadf86171d1
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1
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
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing SelfAdjointCongruence PairPointEvaluation MvPowerSeries
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : ALinAdjSt := by
  intro C _ _ V O _ _ dd Y e eb heI hebI he0 heb0 hhom hW u hu hV1 v hv
  have hl := V.l_prime.two_le
  obtain ⟨M, hMdef⟩ : ∃ M : Pt C 1 dd, M = mulL Y.B.G.F V.l := ⟨_, rfl⟩
  have hM0 : ∀ j, constantCoeff (M j) = 0 := fun j => by rw [hMdef]; exact FirstUnitSeriesIntegrality.multiplication_constantCoeff_zero Y.B.G V.l j
  have hMI : ∀ j, IntS V (M j) := fun j => by rw [hMdef]; exact FirstUnitSeriesIntegrality.mulL_int Y.B.G Y.intF V.l j
  have hMF : ∀ k, FrobX V (M k) := fun k μ hμ => by rw [hMdef]; exact mulLFrob_holds C V O dd Y k μ hμ
  obtain ⟨v', hv'def⟩ : ∃ v' : Fin dd → C, v' = linAct eb v := ⟨_, rfl⟩
  have hv' : ∀ i, V.Ge 0 (v' i) := fun i => by
    rw [hv'def]
    exact VF.Ge.sum fun j _ => VF.Ge.mul_int (hebI i _) (hv j)
  obtain ⟨T, hTdef⟩ : ∃ T : PS C 1 dd, T = zl v (FB.expS C (ev (n := 2) ![comp1 e (pt C dd 0), pt C dd 1] Y.h -
      ev (n := 2) ![pt C dd 0, comp1 eb (pt C dd 1)] Y.h)) := ⟨_, rfl⟩
  have hS : ∀ w, zl w Y.u1 = MvPowerSeries.C (V.l : C) * Y.sgP w - ev (n := 1) ![M] (Y.sgP w) := fun w => by
    rw [linear_part_first_unit, hMdef, MvPowerSeries.smul_eq_C_mul]
  have hT : T = Y.sgP v' - ev (n := 1) ![e] (Y.sgP v) := by
    rw [hTdef, constant_zero_first_zero_self Y e eb he0 heb0 v, hv'def]
  have hTI : IntS V T := by rw [hTdef]; exact intS_zl hv hW
  have hsg0 : ∀ w, constantCoeff (Y.sgP w) = 0 := fun w => OActSelf.cc_sgP Y w
  have hT0 : constantCoeff T = 0 := by
    rw [hT, map_sub, hsg0, const_ev (z0_1 e he0) (hsg0 v), sub_zero]
  have hS0 : ∀ w, constantCoeff (zl w Y.u1) = 0 := fun w => by
    rw [hS, map_sub, map_mul, hsg0, const_ev (z0_1 M hM0) (hsg0 w), mul_zero, sub_zero]
  have hSI : ∀ w, (∀ i, V.Ge 0 (w i)) → IntS V (zl w Y.u1) := fun w hw => intS_zl hw (first_unit_series_integral C V O dd Y)

  have key : ev (n := 1) ![e] (zl v Y.u1) + MvPowerSeries.C (V.l : C) * T = zl v' Y.u1 + ev (n := 1) ![M] T := by
    rw [hS, hS, hT, ev_sub (z0_1 e he0), ev_mul (z0_1 e he0), ev_C, ev_sub (z0_1 M hM0), eval_single_comp he0 hM0,
      eval_single_comp hM0 he0, hMdef, mulL_comm Y.B.G he0 hhom]
    ring

  obtain ⟨γ0, hγ0def⟩ : ∃ γ0 : Fin dd → PowerSeries C, γ0 = fun i => u i • (MvPowerSeries.X () : PowerSeries C) :=
    ⟨_, rfl⟩
  have hc : ∀ i n, PowerSeries.coeff n (γ0 i) = if n = 1 then u i else 0 := fun i n => by
    rw [hγ0def]
    show PowerSeries.coeff n (u i • (MvPowerSeries.X () : PowerSeries C)) = _
    rw [map_smul, coeffX', smul_eq_mul]
    split_ifs <;> simp
  have hcv0 : IsCv V γ0 := fun i => ⟨by
      have := hc i 0
      rw [if_neg (by omega)] at this
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this, fun n => by
      rw [hc]
      split_ifs
      · exact hu i
      · exact VF.Ge.zero 0⟩
  have hγz : ∀ j, constantCoeff (γ0 j) = 0 := fun j => (hcv0 j).1
  have hγI : ∀ j, IntS V (γ0 j) := fun j => intS_cv (hcv0 j).2
  have hG : HasSubst (fun q : Fin 1 × Fin dd => γ0 q.2) := hasSubst_of_constantCoeff_zero fun q => hγz q.2
  have hδ0 : ∀ φ : Pt C 1 dd, (∀ j, constantCoeff (φ j) = 0) →
      ∀ k, constantCoeff (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (φ k)) = 0 :=
    fun φ hφ k => constantCoeff_subst_eq_zero hG (fun q => hγz q.2) (hφ k)
  have hδI : ∀ φ : Pt C 1 dd, (∀ j, IntS V (φ j)) →
      ∀ k, IntS V (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (φ k)) :=
    fun φ hφ k => intS_subst (a := fun q : Fin 1 × Fin dd => γ0 q.2) (fun q => hγz q.2) (fun q => hγI q.2) (hφ k)
  have hδcv : ∀ φ : Pt C 1 dd, (∀ j, constantCoeff (φ j) = 0) → (∀ j, IntS V (φ j)) →
      IsCv V (fun k => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (φ k)) :=
    fun φ h0 hI k => ⟨hδ0 φ h0 k, fun n => hδI φ hI k (Finsupp.single () n)⟩
  have hcomp : ∀ φ : Pt C 1 dd, (∀ j, constantCoeff (φ j) = 0) → ∀ f : PS C 1 dd,
      subst (fun q : Fin 1 × Fin dd => γ0 q.2) (ev (n := 1) ![φ] f) =
        subst (fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (φ q.2)) f := by
    intro φ hφ f
    have hφS : HasSubst (fun q : Fin 1 × Fin dd => φ q.2) := hasSubst_of_constantCoeff_zero fun q => hφ q.2
    rw [eval_single_eq_subst, subst_comp_subst_apply hφS hG]
  have k2 := congrArg (subst (fun q : Fin 1 × Fin dd => γ0 q.2)) key
  rw [subst_add hG, subst_add hG, ← MvPowerSeries.smul_eq_C_mul, subst_smul hG, hcomp e he0, hcomp M hM0] at k2
  have k3 := congrArg (PowerSeries.coeff V.l) k2
  rw [map_add, map_add, map_smul, smul_eq_mul] at k3

  have hA1 := coeff_l_frob (hSI v hv) (hS0 v) (linear_part_unit_frobenius Y hv) (hδcv e he0 heI)
  have hlin : ∀ i, PowerSeries.coeff 1 (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (e i)) = linAct e u i := fun i => by
    rw [coeff_one_subst_curve (he0 i) hγz]
    unfold linAct
    exact Finset.sum_congr rfl fun j _ => by rw [hc, if_pos rfl]
  simp only [hlin] at hA1
  rw [← aLin_eq] at hA1
  have hA3 := coeff_l_frob (hSI v' hv') (hS0 v') (linear_part_unit_frobenius Y hv') hcv0
  simp only [hc, if_pos] at hA3
  rw [← aLin_eq] at hA3
  have hA2 : V.MM ((V.l : C) * PowerSeries.coeff V.l (subst (fun q : Fin 1 × Fin dd => γ0 q.2) T)) :=
    mm_l_mul (intS_subst (a := fun q : Fin 1 × Fin dd => γ0 q.2) (fun q => hγz q.2) (fun q => hγI q.2) hTI
      (Finsupp.single () V.l))
  have hLow : ∀ k, LowMM V (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (M k)) := by
    intro k n hn
    rcases Nat.lt_or_ge n V.l with h | h
    · exact coeff_lt_frob (hM0 k) (hMF k) hcv0 n h
    · have hnl : n = V.l := le_antisymm hn h
      subst hnl
      have h1 := coeff_l_frob (hMI k) (hM0 k) (hMF k) hcv0
      simp only [hc, if_pos] at h1
      have h2 := hV1 k
      rw [← hMdef] at h2
      have h3 := mm_add h1 h2
      rwa [sub_add_cancel] at h3
  have hA4 : V.MM (PowerSeries.coeff V.l
      (subst (fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (M q.2)) T)) :=
    lowMM_subst (a := fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (M q.2))
      (fun q => hδ0 M hM0 q.2) (fun q => hδI M hMI q.2) (fun q => hLow q.2) hTI hT0 V.l le_rfl
  rw [← hv'def]
  obtain ⟨A1, hA1d⟩ : ∃ A1, A1 = PowerSeries.coeff V.l
    (subst (fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (e q.2)) (zl v Y.u1)) := ⟨_, rfl⟩
  obtain ⟨A3, hA3d⟩ : ∃ A3, A3 = PowerSeries.coeff V.l (subst (fun q : Fin 1 × Fin dd => γ0 q.2) (zl v' Y.u1)) :=
    ⟨_, rfl⟩
  rw [← hA1d, ← hA3d] at k3
  rw [← hA1d] at hA1
  rw [← hA3d] at hA3
  have efin : Y.aLin (linAct e u) v - Y.aLin u v' =
      (A3 - Y.aLin u v') - (A1 - Y.aLin (linAct e u) v) + (A1 - A3) := by ring
  have e13 : A1 - A3 = PowerSeries.coeff V.l
      (subst (fun q : Fin 1 × Fin dd => subst (fun q : Fin 1 × Fin dd => γ0 q.2) (M q.2)) T) -
        (V.l : C) * PowerSeries.coeff V.l (subst (fun q : Fin 1 × Fin dd => γ0 q.2) T) := by
    linear_combination k3
  rw [efin, e13]
  exact mm_add (mm_sub hA3 hA1) (mm_sub hA4 hA2)
end Formalism.L2.FormalSeriesBounds
