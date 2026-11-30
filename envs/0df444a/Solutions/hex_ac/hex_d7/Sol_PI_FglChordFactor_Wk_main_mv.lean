-- Prove2me | solution 1 for PI.FglChordFactor.Wk.main_mv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:08:07.870097+00:00
-- url     : https://prove2.me/submissions/ef99722c-5340-4b2d-a651-4bf4080f05e9

import Mathlib
import Definitions.hex_08.hex_03.Def_Formalism_PeriodIntegrals_FglChordFactor
import Definitions.hex_24.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_SubstBivariateSeriesDifferencePair
import Definitions.hex_da.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_FormalGroupChordFactor
import Theorems.hex_48.hex_e3.Thm_P2M_PI_FglChordFactor_Wk_F__at_aa_34077df8c2da
import Theorems.hex_fd.hex_07.Thm_P2M_PI_FglChordFactor_Wk_F__eq_d897049dae08
import Theorems.hex_71.hex_68.Thm_P2M_PI_FglChordFactor_Wk_wq_const__1de777e7fcd2
import Theorems.hex_ae.hex_1b.Thm_PI_AddIntG_Wk_coeff_one_flog
import Theorems.hex_24.hex_03.Thm_PI_AddIntG_Wk_exists_intS
import Theorems.hex_d3.hex_37.Thm_PI_AddIntG_Wk_inv_mem_SerS
import Theorems.hex_45.hex_f9.Thm_PI_AddIntG_Wk_mem_SerS
import Theorems.hex_dd.hex_5f.Thm_PI_AddIntG_Wk_mvsubst_mem_SerS
import Theorems.hex_67.hex_f8.Thm_PI_AddIntG_Wk_subst_left_inv
import Theorems.hex_2a.hex_d5.Thm_PI_AddIntG_Wk_subst_mem_SerS
import Theorems.hex_8c.hex_b5.Thm_PI_AddIntG_Wk_wq_mem
import Theorems.hex_92.hex_c9.Thm_PI_FglChordFactor_Wk_D_const
import Theorems.hex_d8.hex_0b.Thm_PI_FglChordFactor_Wk_F_at_ia
import Theorems.hex_c7.hex_64.Thm_PI_FglChordFactor_Wk_P_at_diagonal
import Theorems.hex_d1.hex_ce.Thm_PI_FglChordFactor_Wk_P_at_inverse
import Theorems.hex_a4.hex_c1.Thm_PI_FglChordFactor_Wk_X_mem_SerS
import Theorems.hex_1b.hex_60.Thm_PI_FglChordFactor_Wk_cc_msubst
import Theorems.hex_2d.hex_1f.Thm_PI_FglChordFactor_Wk_cc_psubst
import Theorems.hex_78.hex_3a.Thm_PI_FglChordFactor_Wk_constantCoeff_inverse_variable
import Theorems.hex_9d.hex_f6.Thm_PI_FglChordFactor_Wk_fact_div
import Theorems.hex_d5.hex_e3.Thm_PI_FglChordFactor_Wk_flog_const
import Theorems.hex_b4.hex_25.Thm_PI_FglChordFactor_Wk_formal_add_first_zero
import Theorems.hex_b1.hex_e6.Thm_PI_FglChordFactor_Wk_formal_sub_first_zero
import Theorems.hex_70.hex_01.Thm_PI_FglChordFactor_Wk_hasSubst2
import Theorems.hex_52.hex_ce.Thm_PI_FglChordFactor_Wk_iW_const
import Theorems.hex_18.hex_90.Thm_PI_FglChordFactor_Wk_iW_mem
import Theorems.hex_92.hex_20.Thm_PI_FglChordFactor_Wk_isWq_bridge
import Theorems.hex_d9.hex_5f.Thm_PI_FglChordFactor_Wk_mulD_at
import Theorems.hex_cf.hex_43.Thm_PI_FglChordFactor_Wk_serS_unit
import Theorems.hex_fd.hex_be.Thm_PI_FglChordFactor_Wk_subst_pair_first_series
import Theorems.hex_5d.hex_ec.Thm_PI_FglChordFactor_Wk_subst_pair_first_variable
import Theorems.hex_03.hex_84.Thm_PI_FglChordFactor_Wk_subst_pair_second_series
import Theorems.hex_47.hex_3f.Thm_PI_FglChordFactor_Wk_subst_pair_second_variable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.FglChordFactor PI.FglChordFactor.Wk
open PI.AddIntG.Wk (SerS mem_SerS inv_mem_SerS mvsubst_mem_SerS subst_mem_SerS)
namespace PI.FglChordFactor.Wk
theorem _root_.solution (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℂ_[p]) (wq ex : PowerSeries ℂ_[p])
    (h1 : IsIntP W.a₁) (h2 : IsIntP W.a₂) (h3 : IsIntP W.a₃) (h4 : IsIntP W.a₄) (h6 : IsIntP W.a₆)
    (hW : IsWq W wq) (hex0 : PowerSeries.constantCoeff ex = 0)
    (hex : PowerSeries.subst ex (flog W wq) = PowerSeries.X)
    (hF : IntegralMv (add (flog W wq) ex (MvPowerSeries.X 0) (MvPowerSeries.X 1) : MvPowerSeries (Fin 2) ℂ_[p])) :
    ∃ n : MvPowerSeries (Fin 2) ℂ_[p], IntegralMv n ∧ MvPowerSeries.constantCoeff n = 1 ∧
      MvPowerSeries.X 0 ^ 2 * (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ -
          MvPowerSeries.X 1 ^ 2 * (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ =
        add (flog W wq) ex (MvPowerSeries.X 0) (MvPowerSeries.X 1) *
          sub (flog W wq) ex (MvPowerSeries.X 0) (MvPowerSeries.X 1) * n := by
  obtain ⟨S, hS⟩ := PI.AddIntG.Wk.exists_intS p
  have hwS : ∀ n, PowerSeries.coeff n wq ∈ S :=
    PI.AddIntG.Wk.wq_mem ((hS _).2 h1) ((hS _).2 h2) ((hS _).2 h3) ((hS _).2 h4) ((hS _).2 h6) (isWq_bridge hW)
  have hiS := iW_mem ((hS _).2 h1) ((hS _).2 h3) hwS
  have hl0 := flog_const W wq
  have hl1 : PowerSeries.coeff 1 (flog W wq) = 1 := PI.AddIntG.Wk.coeff_one_flog (isWq_bridge hW)
  have hexl : PowerSeries.subst (flog W wq) ex = PowerSeries.X := PI.AddIntG.Wk.subst_left_inv hl0 hl1 hex0 hex
  have hwq0 := wq_const' hW
  have ha0 : MvPowerSeries.constantCoeff (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 :=
    MvPowerSeries.constantCoeff_X 0
  have hb0 : MvPowerSeries.constantCoeff (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 :=
    MvPowerSeries.constantCoeff_X 1
  have hia0 := constantCoeff_inverse_variable W wq 0
  have hib0 := constantCoeff_inverse_variable W wq 1
  have haS := X_mem_SerS S 0
  have hbS := X_mem_SerS S 1
  have hiaS : PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (iW W wq) ∈ SerS S (Fin 2) :=
    subst_mem_SerS S ha0 haS (serS_unit hiS)
  have hibS : PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) (iW W wq) ∈ SerS S (Fin 2) :=
    subst_mem_SerS S hb0 hbS (serS_unit hiS)
  have hwaS : PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq ∈ SerS S (Fin 2) :=
    subst_mem_SerS S ha0 haS (serS_unit hwS)
  have hwbS : PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq ∈ SerS S (Fin 2) :=
    subst_mem_SerS S hb0 hbS (serS_unit hwS)
  have hFS : add (flog W wq) ex (MvPowerSeries.X 0) (MvPowerSeries.X 1) ∈ SerS S (Fin 2) :=
    (mem_SerS S _).2 fun e => (hS _).2 (hF e)
  have hF'S : sub (flog W wq) ex (MvPowerSeries.X 0) (MvPowerSeries.X 1) ∈ SerS S (Fin 2) := by
    rw [F'_eq hW]
    exact mvsubst_mem_SerS S (Fin.forall_fin_two.2 ⟨by simpa using ha0, by simpa using hib0⟩)
      (Fin.forall_fin_two.2 ⟨by simpa using haS, by simpa using hibS⟩) hFS
  have hPS : Pser wq ∈ SerS S (Fin 2) := by
    rw [Pser]
    exact sub_mem (mul_mem (pow_mem haS 2) hwaS) (mul_mem (pow_mem hbS 2) hwbS)
  have hXS : ∀ n, PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ_[p]) ∈ S := by
    intro n
    rw [PowerSeries.coeff_X]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  have hsX : PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (PowerSeries.X : PowerSeries ℂ_[p]) =
      MvPowerSeries.X 0 := PowerSeries.subst_X (PowerSeries.HasSubst.X 0)
  have hX0ne : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) ≠ 0 := by
    intro h0
    have := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h0
    simp at this
  have hX1ne : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) ≠ 0 := by
    intro h0
    have := congrArg (MvPowerSeries.coeff (Finsupp.single 1 1)) h0
    simp at this

  obtain ⟨P1, hP1S, hPd⟩ := fact_div PowerSeries.constantCoeff_X hXS hPS (by rw [hsX]; exact P_at_diagonal wq)
  rw [hsX] at hPd
  obtain ⟨U', hU'S, hF'd⟩ := fact_div PowerSeries.constantCoeff_X hXS hF'S (by rw [hsX]; exact F'_at_aa hex0)
  rw [hsX] at hF'd
  obtain ⟨U, hUS, hFd⟩ := fact_div (iW_const W wq) hiS hFS (F_at_ia hW hex0)
  have hs := hasSubst2 ha0 hia0
  have hDa : MvPowerSeries.constantCoeff
      (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (Dser W wq)) = 1 := by
    rw [cc_psubst ha0, D_const]
  have hne : PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (iW W wq) - MvPowerSeries.X 0 ≠ 0 := by
    intro h0
    have hiD := mulD_at W wq (PowerSeries.HasSubst.X (S := ℂ_[p]) (0 : Fin 2))
    have h5 : MvPowerSeries.X 0 * (1 + PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p])
        (Dser W wq)) = 0 := by
      linear_combination hiD - PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (Dser W wq) * h0
    rcases mul_eq_zero.1 h5 with h | h
    · exact hX0ne h
    · have h7 := congrArg MvPowerSeries.constantCoeff h
      rw [map_add, map_one, hDa, map_zero] at h7
      norm_num at h7
  have hP1z : MvPowerSeries.subst ![MvPowerSeries.X 0,
      PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (iW W wq)] P1 = 0 := by
    have hz := P_at_inverse hW
    rw [hPd, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_sub hs, subst_pair_first_variable hs, subst_pair_second_variable hs] at hz
    exact (mul_eq_zero.1 hz).resolve_left hne
  obtain ⟨P2, hP2S, hP1d⟩ := fact_div (iW_const W wq) hiS hP1S hP1z

  have hs0 := hasSubst2 (map_zero (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℂ_[p]))) hb0
  have hφ0 : ∀ i, MvPowerSeries.constantCoeff
      (![(0 : MvPowerSeries (Fin 2) ℂ_[p]), MvPowerSeries.X 1] i) = 0 :=
    Fin.forall_fin_two.2 ⟨by simp, by simpa using hb0⟩
  have e_ia0 : MvPowerSeries.subst ![(0 : MvPowerSeries (Fin 2) ℂ_[p]), MvPowerSeries.X 1]
      (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (iW W wq)) = 0 := by
    rw [subst_pair_first_series hs0, PowerSeries.subst_zero_of_constantCoeff_zero (iW_const W wq)]
  have hUc : MvPowerSeries.constantCoeff U = 1 := by
    have e := congrArg (MvPowerSeries.subst ![(0 : MvPowerSeries (Fin 2) ℂ_[p]), MvPowerSeries.X 1]) hFd
    rw [formal_add_first_zero hexl, MvPowerSeries.subst_mul hs0, MvPowerSeries.subst_sub hs0, subst_pair_second_variable hs0, e_ia0, sub_zero] at e
    have e2 : MvPowerSeries.subst ![(0 : MvPowerSeries (Fin 2) ℂ_[p]), MvPowerSeries.X 1] U = 1 := by
      refine mul_left_cancel₀ hX1ne ?_
      rw [mul_one]; exact e.symm
    rw [← cc_msubst hs0 hφ0 U, e2, map_one]
  have hU'c : MvPowerSeries.constantCoeff U' = -1 := by
    have e := congrArg (MvPowerSeries.subst ![(0 : MvPowerSeries (Fin 2) ℂ_[p]), MvPowerSeries.X 1]) hF'd
    rw [formal_sub_first_zero hW hexl, MvPowerSeries.subst_mul hs0, MvPowerSeries.subst_sub hs0, subst_pair_second_variable hs0, subst_pair_first_variable hs0,
      sub_zero] at e
    have hiD1 := mulD_at W wq (PowerSeries.HasSubst.X (S := ℂ_[p]) (1 : Fin 2))
    have hDb : MvPowerSeries.constantCoeff
        (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) (Dser W wq)) = 1 := by
      rw [cc_psubst hb0, D_const]
    have h5 : MvPowerSeries.X 1 * (MvPowerSeries.subst ![(0 : MvPowerSeries (Fin 2) ℂ_[p]), MvPowerSeries.X 1] U' *
        PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) (Dser W wq) + 1) = 0 := by
      linear_combination hiD1 - PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) (Dser W wq) * e
    have h7 := congrArg MvPowerSeries.constantCoeff ((mul_eq_zero.1 h5).resolve_left hX1ne)
    rw [map_add, map_mul, hDb, map_one, map_zero, mul_one, cc_msubst hs0 hφ0 U'] at h7
    linear_combination h7
  have hP2c : MvPowerSeries.constantCoeff P2 = -1 := by
    have hPP : Pser wq = (MvPowerSeries.X 1 - MvPowerSeries.X 0) *
        ((MvPowerSeries.X 1 - PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (iW W wq)) * P2) := by
      rw [hPd, hP1d]
    have e := congrArg (MvPowerSeries.subst ![(0 : MvPowerSeries (Fin 2) ℂ_[p]), MvPowerSeries.X 1]) hPP
    rw [Pser] at e
    simp only [MvPowerSeries.subst_sub hs0, MvPowerSeries.subst_mul hs0, MvPowerSeries.subst_pow hs0, subst_pair_first_variable hs0,
      subst_pair_second_variable hs0, subst_pair_second_series hs0, e_ia0] at e
    have h5 : MvPowerSeries.X 1 ^ 2 * (MvPowerSeries.subst ![(0 : MvPowerSeries (Fin 2) ℂ_[p]), MvPowerSeries.X 1] P2 +
        PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq) = 0 := by
      linear_combination -e
    have h7 := congrArg MvPowerSeries.constantCoeff ((mul_eq_zero.1 h5).resolve_left (pow_ne_zero 2 hX1ne))
    rw [map_add, cc_psubst hb0, hwq0, map_zero, cc_msubst hs0 hφ0 P2] at h7
    linear_combination h7

  have hwa0 : MvPowerSeries.constantCoeff (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq) = 1 := by
    rw [cc_psubst ha0, hwq0]
  have hwb0 : MvPowerSeries.constantCoeff (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq) = 1 := by
    rw [cc_psubst hb0, hwq0]
  have hV0 : MvPowerSeries.constantCoeff (-U') = 1 := by rw [map_neg, hU'c, neg_neg]
  have hUi : U * U⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [hUc]; exact one_ne_zero)
  have hVi : (-U') * (-U')⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [hV0]; exact one_ne_zero)
  have hwa : PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq *
      (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel _ (by rw [hwa0]; exact one_ne_zero)
  have hwb : PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq *
      (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel _ (by rw [hwb0]; exact one_ne_zero)
  have hnS : -(P2 * U⁻¹ * (-U')⁻¹) * (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ *
      (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ ∈ SerS S (Fin 2) :=
    mul_mem (mul_mem (neg_mem (mul_mem (mul_mem hP2S (inv_mem_SerS S hUc hUS)) (inv_mem_SerS S hV0 (neg_mem hU'S))))
      (inv_mem_SerS S hwa0 hwaS)) (inv_mem_SerS S hwb0 hwbS)
  refine ⟨-(P2 * U⁻¹ * (-U')⁻¹) * (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ *
      (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹, ?_, ?_, ?_⟩
  · intro e
    exact (hS _).1 ((mem_SerS S _).1 hnS e)
  · simp only [map_mul, map_neg, MvPowerSeries.constantCoeff_inv, hP2c, hUc, hU'c, hwa0, hwb0]
    norm_num
  · have hPd' : MvPowerSeries.X 0 ^ 2 * PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq -
        MvPowerSeries.X 1 ^ 2 * PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq =
        (MvPowerSeries.X 1 - MvPowerSeries.X 0) * P1 := hPd
    rw [hFd, hF'd]
    linear_combination
      (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) ^ 2 *
        (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹) * hwa +
      ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) ^ 2 *
        (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹) * hwb +
      ((PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ *
        (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹) * hPd' +
      ((PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ *
        (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ *
        (MvPowerSeries.X 1 - MvPowerSeries.X 0)) * hP1d -
      ((MvPowerSeries.X 1 - PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (iW W wq)) *
        (MvPowerSeries.X 1 - MvPowerSeries.X 0) * P2 *
        (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ *
        (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹) * hUi -
      ((MvPowerSeries.X 1 - PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) (iW W wq)) *
        (MvPowerSeries.X 1 - MvPowerSeries.X 0) * P2 *
        (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ *
        (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) wq)⁻¹ * U * U⁻¹) * hVi
end PI.FglChordFactor.Wk
