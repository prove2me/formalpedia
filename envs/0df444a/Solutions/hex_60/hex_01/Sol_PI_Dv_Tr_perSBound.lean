-- Prove2me | solution 1 for PI.Dv.Tr.perSBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:09:49.304963+00:00
-- url     : https://prove2.me/submissions/33611fc5-86d2-41ca-9ec1-e5f172be41f6

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_e8.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_TraceFormulaOfRankDegree
import Definitions.hex_ba.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_ESMulESOfNeZero
import Definitions.hex_be.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_CharacteristicPolynomialCompatibility
import Definitions.hex_f7.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_NormAtAddLe
import Definitions.hex_b4.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegGeOfInj
import Definitions.hex_85.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_FgOfLeL
import Definitions.hex_4e.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegTop
import Definitions.hex_25.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_RankIdentity
import Definitions.hex_9f.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_PerSAlg
import Definitions.hex_d0.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_MemRangeIdem
import Definitions.hex_4d.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_PerSLat
import Theorems.hex_ab.hex_a3.Thm_PI_Dv_Tr_epsSum_mem
import Theorems.hex_4f.hex_1a.Thm_PI_Dv_Tr_epsSum_norm
import Theorems.hex_94.hex_e4.Thm_PI_Dv_Tr_epsSum_apply_smul
import Theorems.hex_93.hex_d3.Thm_PI_Dv_Tr_e_fix
import Theorems.hex_32.hex_b4.Thm_PI_Dv_Tr_move_range
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e7.hex_bf.Thm_Formalism_HN_piSum
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_26.hex_f8.Thm_PI_Dv_Tr_choose_gh
import Theorems.hex_0c.hex_88.Thm_PI_Dv_Tr_degL_eq
import Theorems.hex_aa.hex_84.Thm_PI_Dv_Tr_deg_ge_of_inj
import Theorems.hex_14.hex_38.Thm_PI_Dv_Tr_dim_sq_le
import Theorems.hex_fa.hex_4b.Thm_PI_Dv_Tr_fg_of_le_L
import Theorems.hex_13.hex_08.Thm_PI_Dv_Tr_finrank_range_eps_mul_eS_eq_nS_mul
import Theorems.hex_27.hex_64.Thm_PI_Dv_Tr_inj_phi
import Theorems.hex_b5.hex_e1.Thm_PI_Dv_Tr_inj_psi
import Theorems.hex_7d.hex_c8.Thm_PI_Dv_Tr_realize_le
import Theorems.hex_5f.hex_27.Thm_PI_Dv_Tr_rkL_cut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.Tr
open PI.Dv Module NumberField
set_option maxHeartbeats 1000000
namespace PI.Dv.Tr
theorem _root_.solution : PerSBound := by
  intro K _ _ _ _ G _ _ T P0 P hM A ρ hA s
  classical
  have hfd : FiniteDimensional K A.V := Module.Finite.of_basis A.b
  set ρR := Formalism.HermitianLatticesTheory.realize A.b A.X with hρR
  set n := nS T P s with hndef
  set r0 := rS T P0 A ρ s with hr0def
  set L1s := cut A ρ (eps P * eS T s) A.L with hL1sdef
  set L0s := cut A ρ (eps P0 * eS T s) A.L with hL0sdef
  set dK : ℝ := (finrank ℚ K : ℝ) with hdK
  have hdK0 : 0 < dK := by rw [hdK]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hL1s : L1s ≤ A.L := inf_le_left
  have hL0s : L0s ≤ A.L := inf_le_left
  have lat : ∀ N : Submodule (𝓞 K) A.V, N ≤ A.L → Formalism.HN.IsLat ρR N :=
    fun N hN => (Formalism.HN.plLat K A.V A.ι A.b A.X hA.1.1 N (fg_of_le_L A hA.1 N hN)).1
  have hrkZ : ∀ N : Submodule (𝓞 K) A.V, N ≤ A.L → (Formalism.HN.rk ρR N : ℝ) = dK * (Formalism.HN.rkK N : ℝ) := by
    intro N hN
    rw [(Formalism.HN.plLat K A.V A.ι A.b A.X hA.1.1 N (fg_of_le_L A hA.1 N hN)).2.1]
    push_cast
    rfl
  have hrk1 : Formalism.HN.rkK L1s = n * r0 := by
    show rkL A (cut A ρ (eps P * eS T s) A.L) = _
    rw [rkL_cut A hA.1, finrank_range_eps_mul_eS_eq_nS_mul T P0 P hM ρ s, hr0def, rS, rkL_cut A hA.1]
  have hrk0 : Formalism.HN.rkK L0s = r0 := rfl
  by_cases hn0 : n = 0
  · have h1 : degL A L1s = 0 := by
      unfold degL; rw [hrk1, hn0, zero_mul, Nat.cast_zero, zero_mul]
    rw [h1, hn0]
    simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  obtain ⟨cB, g, h, hlift, hN⟩ := choose_gh T s P0 P (hM s)
  set Pi0 : Submodule (𝓞 K) (Fin n → A.V) := Submodule.pi Set.univ (fun _ => L0s) with hPi0
  set ρP := Formalism.HN.piReal (fun _ : Fin n => ρR) with hρP
  obtain ⟨hPiLat, hPirk, hPideg, -⟩ := Formalism.HN.piSum (𝓞 K) (Fin n) (fun _ => A.V) (fun _ => _)
    (fun _ => ρR) (fun _ => L0s) (fun _ => lat _ hL0s)
  have hnormP : ∀ x : Fin n → A.V, ‖ρP x‖ ^ 2 = ∑ j, ‖ρR (x j)‖ ^ 2 := by
    intro x
    rw [hρP, PiLp.norm_sq_eq_of_L2]
    rfl
  have hcoord : ∀ (x : Fin n → A.V) j, ‖ρR (x j)‖ ≤ ‖ρP x‖ := by
    intro x j
    have h1 : ‖ρR (x j)‖ ^ 2 ≤ ‖ρP x‖ ^ 2 := by
      rw [hnormP]
      exact Finset.single_le_sum (f := fun j => ‖ρR (x j)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  have hmemPi : ∀ x : Fin n → A.V, x ∈ Pi0 ↔ ∀ j, x j ∈ L0s := by
    intro x; simp [hPi0, Submodule.mem_pi]
  have hHpos : (0 : ℝ) < Fintype.card P.H := by exact_mod_cast Fintype.card_pos
  have hH0pos : (0 : ℝ) < Fintype.card P0.H := by exact_mod_cast Fintype.card_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hHK : ((Fintype.card P.H : ℕ) : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH0K : ((Fintype.card P0.H : ℕ) : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

  let fΦ : (Fin n → A.V) →+ A.V :=
    { toFun := fun y => ∑ i, ρ.asAlgebraHom (epsSum P * MonoidAlgebra.of K G (g i)) (y i)
      map_zero' := by simp
      map_add' := by intro y z; simp [Finset.sum_add_distrib] }
  have hfΦ : ∀ y, fΦ y = ∑ i, ρ.asAlgebraHom (epsSum P * MonoidAlgebra.of K G (g i)) (y i) := fun y => rfl
  have hΦ1 : ∀ y ∈ Pi0, fΦ y ∈ L1s := by
    intro y hy
    rw [hmemPi] at hy
    rw [hfΦ]
    refine Submodule.mem_inf.mpr ⟨A.L.sum_mem fun i _ => epsSum_mem A ρ hA P (g i) _ (Submodule.mem_inf.mp (hy i)).1, ?_⟩
    show _ ∈ LinearMap.range (ρ.asAlgebraHom (eps P * eS T s))
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [epsSum_apply_smul]
    exact Submodule.smul_mem _ _ (move_range T s ρ P P0 (g i) (y i)
      (e_fix T s ρ P0 (y i) (Submodule.mem_inf.mp (hy i)).2))
  have hΦ2 : ∀ y ∈ Pi0, fΦ y = 0 → y = 0 := by
    intro y hy h0
    rw [hmemPi] at hy
    rw [hfΦ] at h0
    simp only [epsSum_apply_smul, ← Finset.smul_sum] at h0
    have h0' := (smul_eq_zero.mp h0).resolve_left hHK
    exact inj_phi T s P0 P cB g h hlift ρ hN y (fun i => (Submodule.mem_inf.mp (hy i)).2) h0'
  have hΦ3 : ∀ y ∈ Pi0, ‖ρR (fΦ y)‖ ≤ ((n : ℝ) * Fintype.card P.H) * ‖ρP y‖ := by
    intro y _
    rw [hfΦ, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i, ‖ρR (ρ.asAlgebraHom (epsSum P * MonoidAlgebra.of K G (g i)) (y i))‖ ≤
        (Fintype.card P.H : ℝ) * ‖ρP y‖ := by
      intro i
      refine (realize_le A.b A.X (fun z => ρ.asAlgebraHom (epsSum P * MonoidAlgebra.of K G (g i)) z)
        (Fintype.card P.H : ℝ) hHpos.le (fun v z => epsSum_norm A ρ hA P (g i) v z) (y i)).trans ?_
      exact mul_le_mul_of_nonneg_left (hcoord y i) hHpos.le
    refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

  let fΨ : A.V →+ (Fin n → A.V) :=
    { toFun := fun x j => ρ.asAlgebraHom (epsSum P0 * MonoidAlgebra.of K G (h j)) x
      map_zero' := by funext j; simp
      map_add' := by intro x y; funext j; simp }
  have hfΨ : ∀ x j, fΨ x j = ρ.asAlgebraHom (epsSum P0 * MonoidAlgebra.of K G (h j)) x := fun x j => rfl
  have hΨ1 : ∀ x ∈ L1s, fΨ x ∈ Pi0 := by
    intro x hx
    rw [hmemPi]
    intro j
    rw [hfΨ]
    refine Submodule.mem_inf.mpr ⟨epsSum_mem A ρ hA P0 (h j) x (Submodule.mem_inf.mp hx).1, ?_⟩
    show _ ∈ LinearMap.range (ρ.asAlgebraHom (eps P0 * eS T s))
    rw [epsSum_apply_smul]
    exact Submodule.smul_mem _ _ (move_range T s ρ P0 P (h j) x (e_fix T s ρ P x (Submodule.mem_inf.mp hx).2))
  have hΨ2 : ∀ x ∈ L1s, fΨ x = 0 → x = 0 := by
    intro x hx h0
    refine inj_psi T s P0 P cB g h hlift ρ hM hN x (Submodule.mem_inf.mp hx).2 fun j => ?_
    have := congrFun h0 j
    rw [hfΨ, epsSum_apply_smul] at this
    exact (smul_eq_zero.mp this).resolve_left hH0K
  have hΨ3 : ∀ x ∈ L1s, ‖ρP (fΨ x)‖ ≤ ((n : ℝ) * Fintype.card P0.H) * ‖ρR x‖ := by
    intro x _
    have hj : ∀ j, ‖ρR (fΨ x j)‖ ≤ (Fintype.card P0.H : ℝ) * ‖ρR x‖ := fun j =>
      realize_le A.b A.X (fun z => ρ.asAlgebraHom (epsSum P0 * MonoidAlgebra.of K G (h j)) z)
        (Fintype.card P0.H : ℝ) hH0pos.le (fun v z => epsSum_norm A ρ hA P0 (h j) v z) x
    have h3 : ‖ρP (fΨ x)‖ ^ 2 ≤ (((n : ℝ) * Fintype.card P0.H) * ‖ρR x‖) ^ 2 := by
      rw [hnormP]
      calc ∑ j, ‖ρR (fΨ x j)‖ ^ 2 ≤ ∑ j : Fin n, ((Fintype.card P0.H : ℝ) * ‖ρR x‖) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hj j) 2
        _ = (n : ℝ) * ((Fintype.card P0.H : ℝ) * ‖ρR x‖) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * ((Fintype.card P0.H : ℝ) * ‖ρR x‖) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            nlinarith
        _ = (((n : ℝ) * Fintype.card P0.H) * ‖ρR x‖) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

  have hrkPi : (Formalism.HN.rk ρP Pi0 : ℝ) = dK * ((n * r0 : ℕ) : ℝ) := by
    rw [hρP, hPi0, hPirk]
    push_cast
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hrkZ L0s hL0s, hrk0]
    ring
  have hrkL1 : (Formalism.HN.rk ρR L1s : ℝ) = dK * ((n * r0 : ℕ) : ℝ) := by rw [hrkZ L1s hL1s, hrk1]
  have hdegPi : Formalism.HN.deg ρP Pi0 = (n : ℝ) * Formalism.HN.deg ρR L0s := by
    rw [hρP, hPi0, hPideg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have degΦ := deg_ge_of_inj ρP ρR Pi0 L1s hPiLat (lat L1s hL1s) fΦ hΦ1 hΦ2
    (by exact_mod_cast hrkPi.trans hrkL1.symm) ((n : ℝ) * Fintype.card P.H) (by positivity) hΦ3
  have degΨ := deg_ge_of_inj ρR ρP L1s Pi0 (lat L1s hL1s) hPiLat fΨ hΨ1 hΨ2
    (by exact_mod_cast hrkL1.trans hrkPi.symm) ((n : ℝ) * Fintype.card P0.H) (by positivity) hΨ3
  rw [hrkPi, hdegPi] at degΦ
  rw [hrkL1, hdegPi] at degΨ

  have hG1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hla : 0 ≤ laG G := Real.log_nonneg hG1
  have hnG : (n : ℝ) ≤ Fintype.card G := by
    have h1 : n ≤ finrank K (T.W s) := Submodule.finrank_le _
    have h2 := dim_sq_le T s
    have h3 : finrank K (T.W s) ≤ finrank K (T.W s) * finrank K (T.W s) := Nat.le_mul_self _
    exact_mod_cast h1.trans (h3.trans h2)
  have hHG : (Fintype.card P.H : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_subtype_le _
  have hH0G : (Fintype.card P0.H : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_subtype_le _
  have hlog1 : Real.log ((n : ℝ) * Fintype.card P.H) ≤ 2 * laG G := by
    rw [Real.log_mul hnpos.ne' hHpos.ne']
    have a1 := Real.log_le_log hnpos hnG
    have a2 := Real.log_le_log hHpos hHG
    unfold laG; linarith
  have hlog2 : Real.log ((n : ℝ) * Fintype.card P0.H) ≤ 2 * laG G := by
    rw [Real.log_mul hnpos.ne' hH0pos.ne']
    have a1 := Real.log_le_log hnpos hnG
    have a2 := Real.log_le_log hH0pos hH0G
    unfold laG; linarith

  have hc1 := degL_eq A hA.1 L1s hL1s
  have hc0 := degL_eq A hA.1 L0s hL0s
  rw [hrk1] at hc1
  rw [hrk0] at hc0
  set R0 : ℝ := ((n * r0 : ℕ) : ℝ) with hR0
  have hR0nn : 0 ≤ R0 := Nat.cast_nonneg _
  have hexpr : degL A L1s - (n : ℝ) * degL A L0s =
      (2 / dK) * (Formalism.HN.deg ρR L1s - (n : ℝ) * Formalism.HN.deg ρR L0s) := by
    rw [hc1, hc0, hR0]
    push_cast
    ring
  have hD1 : -(dK * R0 * (2 * laG G)) ≤ Formalism.HN.deg ρR L1s - (n : ℝ) * Formalism.HN.deg ρR L0s := by
    have := mul_le_mul_of_nonneg_left hlog1 (by positivity : (0 : ℝ) ≤ dK * R0)
    linarith
  have hD2 : Formalism.HN.deg ρR L1s - (n : ℝ) * Formalism.HN.deg ρR L0s ≤ dK * R0 * (2 * laG G) := by
    have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ dK * R0)
    linarith
  have hc : 0 < 2 / dK := by positivity
  have e1 : (2 / dK) * (dK * R0 * (2 * laG G)) = 4 * R0 * laG G := by field_simp; ring
  have m1 := mul_le_mul_of_nonneg_left hD1 hc.le
  have m2 := mul_le_mul_of_nonneg_left hD2 hc.le
  rw [mul_neg, e1] at m1
  rw [e1] at m2
  have hRla : 0 ≤ R0 * laG G := mul_nonneg hR0nn hla
  show |degL A L1s - (n : ℝ) * degL A L0s| ≤ 5 * laG G * R0
  rw [hexpr, abs_le]
  constructor <;> linarith
end PI.Dv.Tr
