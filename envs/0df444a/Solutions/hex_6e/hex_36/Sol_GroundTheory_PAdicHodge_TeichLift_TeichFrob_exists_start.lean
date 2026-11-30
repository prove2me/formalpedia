-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_start
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:37.375771+00:00
-- url     : https://prove2.me/submissions/1e1e8ffd-170f-4456-949d-50ed991b2a8f

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Theorems.hex_e9.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll_teich
import Theorems.hex_63.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_sum_pow_le
import Theorems.hex_fc.hex_4b.Thm_GroundTheory_PAdicHodge_TeichLift_pow_eq_mul_pow_pred
import Theorems.hex_4e.hex_c4.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistDiff_sub
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_da.hex_05.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_solve_seq
import Theorems.hex_65.hex_95.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_twistFrob_le
import Theorems.hex_77.hex_02.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_untwist_pow_le
import Theorems.hex_1a.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_add
import Theorems.hex_d0.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_res_untwist
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_ae.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_sum_le
import Theorems.hex_a3.hex_1a.Thm_GroundTheory_PAdicHodge_exists_norm_mem_Ioo_of_perfect
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (N : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hAσ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A i j) ≤ C)
    (hA'σ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A' i j) ≤ C)
    (hA'σ2 : ∀ i j, T.extNorm ρ (F.radPow2 ρ) (A' i j) ≤ C)
    (hN : 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1) (i0 : Fin n) :
    ∃ (U : ℕ → Fin n → T.RobbaExt ρ) (e : ℕ → Fin n → T.RobbaExt (F.powRadius ρ)) (c : L),
      0 < ‖c‖ ∧
      (∀ J, T.extNorm ρ (F.radPow ρ) (U J i0 - T.ofAll _ (convAll_algebraMap_teich c) ρ) ≤ ‖c‖ / 2) ∧
      (∀ J, twistDiff (F := F) A N (U J) = e J) ∧
      (∀ J i, T.extNorm (F.powRadius ρ) (topRad _) (e J i) ≤ ‖c‖ / 2 / 2 ^ J) ∧
      (∀ J K, J ≤ K → ∀ i, T.extNorm ρ (F.radPow ρ) (U J i - U K i) ≤ ‖c‖ / 2 / 2 ^ J ∧
        T.extNorm ρ (topRad ρ) (U J i - U K i) ^ p ^ F.a ≤ C * (‖c‖ / 2 / 2 ^ J)) := by
  classical
  have hq2 : 2 ≤ p ^ F.a := F.two_le_q ha
  have hq0 : p ^ F.a ≠ 0 := by omega
  have hσ0 : (0 : ℝ) < F.powRadius ρ := (F.powRadius ρ).2.1
  have hσ1 : (F.powRadius ρ : ℝ) < 1 := (F.powRadius ρ).2.2
  have hσρ : (F.powRadius ρ : ℝ) ≤ ρ := F.powRadius_le_self ρ
  have hρr : (ρ : ℝ) ≤ F.rootRadius ρ := F.le_rootRadius ρ
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hκ0 : 0 < (F.powRadius ρ : ℝ) ^ N := pow_pos hσ0 N
  have hlam0 : 0 ≤ (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) := pow_nonneg hσ0.le _
  have hlam : ((F.powRadius ρ : ℝ) ^ p ^ F.a) ^ N =
      (F.powRadius ρ : ℝ) ^ N * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) := by
    rw [← pow_mul, ← pow_add]; congr 1
    rw [Nat.mul_sub_one, Nat.add_sub_cancel' (Nat.le_mul_of_pos_right N (by omega)), mul_comm]

  set lo : ℝ := 2 ^ p ^ F.a * C * ((F.powRadius ρ : ℝ) ^ p ^ F.a) ^ N with hlo
  set hi : ℝ := (F.powRadius ρ : ℝ) ^ N / (2 * C) with hhi
  have hlo0 : 0 < lo := by positivity
  have hlohi : lo < hi := by
    rw [hlo, hhi, hlam, lt_div_iff₀ (by positivity)]
    have h8 : 2 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) < 1 := by
      have : 0 ≤ 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) := by positivity
      nlinarith
    have e : 2 ^ p ^ F.a * C * ((F.powRadius ρ : ℝ) ^ N * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1))) *
        (2 * C) = (2 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1))) *
          (F.powRadius ρ : ℝ) ^ N := by ring
    rw [e]
    exact (mul_lt_mul_of_pos_right h8 hκ0).trans_le (one_mul _).le
  have hm : (p ^ F.a - 1 : ℕ) ≠ 0 := by omega
  have hαβ : lo ^ (((p ^ F.a - 1 : ℕ) : ℝ)⁻¹) < hi ^ (((p ^ F.a - 1 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_lt_rpow hlo0.le hlohi (by positivity)
  obtain ⟨c, hc1, hc2⟩ := exists_norm_mem_Ioo_of_perfect p (L := L)
    (Real.rpow_pos_of_pos hlo0 _) hαβ
  have ha0 : 0 < ‖c‖ := (Real.rpow_pos_of_pos hlo0 _).trans hc1
  have hclo : lo ≤ ‖c‖ ^ (p ^ F.a - 1) := by
    have := pow_le_pow_left₀ (Real.rpow_pos_of_pos hlo0 _).le hc1.le (p ^ F.a - 1)
    rwa [Real.rpow_inv_natCast_pow hlo0.le hm] at this
  have hchi : ‖c‖ ^ (p ^ F.a - 1) ≤ hi := by
    have := pow_le_pow_left₀ ha0.le hc2.le (p ^ F.a - 1)
    rwa [Real.rpow_inv_natCast_pow (hlo0.trans hlohi).le hm] at this

  set V0 : Fin n → T.RobbaExt ρ := fun j => if j = i0 then T.ofAll _ (convAll_algebraMap_teich c) ρ else 0
    with hV0
  have hV0le : ∀ (r : Set.Ioc (0 : ℝ) ρ) j, T.extNorm ρ r (V0 j) ≤ ‖c‖ := fun r j => by
    simp only [hV0]
    split_ifs
    · rw [extNorm_ofAll_teich]
    · rw [extNorm_zero]; exact ha0.le

  have hP : ∀ i, T.extNorm (F.powRadius ρ) (topRad _)
      (F.twistFrob A N ρ (F.powRadius_le_self ρ) V0 i) ≤ ‖c‖ / 2 := fun i => by
    have h1 := extNorm_twistFrob_le A N (F.powRadius_le_self ρ) V0 (topRad ρ) hC0.le
      (pow_nonneg ha0.le _) (fun i j => hAσ i j)
      (fun j => pow_le_pow_left₀ (T.extNorm_nonneg _ _) (hV0le _ j) _) i
    refine h1.trans ?_
    change ((F.powRadius ρ : ℝ) ^ N)⁻¹ * (C * ‖c‖ ^ p ^ F.a) ≤ ‖c‖ / 2
    rw [pow_eq_mul_pow_pred ‖c‖ (by omega : 1 ≤ p ^ F.a), inv_mul_le_iff₀ hκ0]
    have := mul_le_mul_of_nonneg_left hchi (mul_nonneg hC0.le ha0.le)
    calc C * (‖c‖ * ‖c‖ ^ (p ^ F.a - 1)) = C * ‖c‖ * ‖c‖ ^ (p ^ F.a - 1) := by ring
      _ ≤ C * ‖c‖ * hi := this
      _ = (F.powRadius ρ : ℝ) ^ N * (‖c‖ / 2) := by rw [hhi]; field_simp
  let sσ : Set.Ioc (0 : ℝ) (F.rootRadius ρ) := ⟨F.powRadius ρ, hσ0, hσρ.trans hρr⟩
  have hB : ∀ i, T.extNorm (F.rootRadius ρ) sσ (F.untwist A' N V0 i) ≤ ‖c‖ / 2 := fun i => by
    have h1 := extNorm_untwist_pow_le N A' V0 sσ hC0.le ha0.le (fun i j => hA'σ2 i j)
      (fun j => hV0le _ j) i
    refine (pow_le_pow_iff_left₀ (T.extNorm_nonneg _ _) (by linarith) hq0).1 (h1.trans ?_)
    change ((F.powRadius ρ : ℝ) ^ p ^ F.a) ^ N * (C * ‖c‖) ≤ (‖c‖ / 2) ^ p ^ F.a
    rw [div_pow, le_div_iff₀ (by positivity), pow_eq_mul_pow_pred ‖c‖ (by omega : 1 ≤ p ^ F.a)]
    have := mul_le_mul_of_nonneg_left hclo ha0.le
    calc ((F.powRadius ρ : ℝ) ^ p ^ F.a) ^ N * (C * ‖c‖) * 2 ^ p ^ F.a = ‖c‖ * lo := by
          rw [hlo]; ring
      _ ≤ ‖c‖ * ‖c‖ ^ (p ^ F.a - 1) := this

  set b0 : Fin n → T.RobbaExt ρ := fun i => T.res hρr (F.untwist A' N V0 i) with hb0
  set u : Fin n → T.RobbaExt ρ := V0 + b0 with hu
  have he0 : ∀ i, twistDiff (F := F) A N u i =
      F.twistFrob A N ρ (F.powRadius_le_self ρ) V0 i + -T.res hσρ (b0 i) := fun i => by
    have h1 := congrFun (twistFrob_res_untwist (F := F) A N A' hAA V0) i
    simp only [twistDiff, hu, twistFrob_add, Pi.sub_apply, Pi.add_apply, map_add]
    rw [show F.twistFrob A N ρ (F.powRadius_le_self ρ) b0 i = T.res hσρ (V0 i) from h1]
    ring
  have he0b : ∀ i, T.extNorm (F.powRadius ρ) (topRad _) (twistDiff (F := F) A N u i) ≤ ‖c‖ / 2 :=
    fun i => by
      rw [he0]
      refine (T.extNorm_add_le _ _ _).trans (max_le (hP i) ?_)
      rw [extNorm_neg, hb0, extNorm_res, extNorm_res]
      exact hB i
  obtain ⟨e, z, hez, hstep, heb, hzσ, hzρ⟩ := exists_solve_seq ha A A' hAA N hC hAσ hA'σ hA'σ2 hN
    (twistDiff (F := F) A N u) (half_pos ha0) he0b
  set U : ℕ → Fin n → T.RobbaExt ρ := fun J => u - ∑ j ∈ Finset.range J, z j with hU
  have hUe : ∀ J, twistDiff (F := F) A N (U J) = e J := by
    intro J
    induction J with
    | zero => simp only [hU, Finset.range_zero, Finset.sum_empty, sub_zero]; exact hez.symm
    | succ J ih =>
      have : U (J + 1) = U J - z J := by
        simp only [hU, Finset.sum_range_succ]; abel
      rw [this, twistDiff_sub, ih, hstep J]
  have hdiff : ∀ J K, J ≤ K → U J - U K = ∑ j ∈ Finset.Ico J K, z j := fun J K hJK => by
    simp only [hU]
    rw [← Finset.sum_range_add_sum_Ico _ hJK]; abel
  have hhalf : ∀ J j, J ≤ j → ‖c‖ / 2 / 2 ^ j ≤ ‖c‖ / 2 / 2 ^ J := fun J j h =>
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  refine ⟨U, e, c, ha0, fun J => ?_, hUe, heb, fun J K hJK i => ?_⟩
  ·
    have e1 : U J i0 - T.ofAll _ (convAll_algebraMap_teich c) ρ = b0 i0 + -∑ j ∈ Finset.range J, z j i0 := by
      simp only [hU, hu, Pi.sub_apply, Pi.add_apply, hV0, ↓reduceIte, Finset.sum_apply]; ring
    rw [e1]
    refine (T.extNorm_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [hb0, extNorm_res]; exact hB i0
    · rw [extNorm_neg]
      refine extNorm_sum_le _ _ _ (by positivity) fun j _ => (hzσ j i0).trans ?_
      simpa using hhalf 0 j (Nat.zero_le j)
  · rw [show U J i - U K i = (U J - U K) i from rfl, hdiff J K hJK, Finset.sum_apply]
    refine ⟨extNorm_sum_le _ _ _ (by positivity) fun j hj =>
      (hzσ j i).trans (hhalf J j (Finset.mem_Ico.1 hj).1), ?_⟩
    exact extNorm_sum_pow_le _ _ _ hq0 (by positivity) fun j hj =>
      (hzρ j i).trans (mul_le_mul_of_nonneg_left (hhalf J j (Finset.mem_Ico.1 hj).1) hC0.le)
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
