-- Prove2me | solution 1 for GlobalTheory.SiegTwo.sg_jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:26:24.889997+00:00
-- url     : https://prove2.me/submissions/034fba42-ca2b-4796-b34c-3d325e8fbee6

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_3d.hex_cf.Thm_GlobalTheory_SiegTwo_gen_mem
import Theorems.hex_96.hex_e2.Thm_GlobalTheory_SiegTwo_dm_mem
import Theorems.hex_a4.hex_d0.Thm_GlobalTheory_SiegTwo_Form_congr
import Theorems.hex_ee.hex_65.Thm_GlobalTheory_SiegTwo_form_cth
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_QFam_HasQ_add
import Theorems.hex_e6.hex_04.Thm_GlobalTheory_QFam_HasQ_const_mul
import Theorems.hex_9f.hex_cf.Thm_GlobalTheory_SiegQ_hasQ_tc
import Theorems.hex_09.hex_e9.Thm_GlobalTheory_SiegQ_norm_qv_lt
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_SiegQ_tc_zero
import Theorems.hex_2f.hex_a4.Thm_GlobalTheory_Sieg_DlogOne_E_eq
import Theorems.hex_44.hex_fd.Thm_GlobalTheory_Sieg_DlogOne_LD_zpow_neg
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr
import Theorems.hex_bb.hex_54.Thm_GlobalTheory_Sieg_Model_ee_ne_zero
import Theorems.hex_15.hex_d4.Thm_GlobalTheory_Sieg_Model_ee_pt_pow
import Theorems.hex_60.hex_c6.Thm_GlobalTheory_Sieg_Model_exponent_exact
import Theorems.hex_14.hex_50.Thm_GlobalTheory_Sieg_Model_norm_ee
import Theorems.hex_6a.hex_03.Thm_GlobalTheory_Sieg_ThQuot_ee_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
theorem _root_.solution {c : ℕ} {b : ℤ} (hM : 0 < M) (hadm : admitted c ![(A : ℚ) / M, (b : ℚ) / M]) (h1 : ¬ (M : ℤ) ∣ A)
    (h2 : ¬ (M : ℤ) ∣ A * c) :
    ∃ (k : ℤ) (a g : ℕ → ℂ),
      HasQ M (fun τ => sg c ![(A : ℚ) / M, (b : ℚ) / M] τ * ee (-((k : ℂ) / M) * (τ : ℂ))) a ∧
      HasQ M (fun τ => -cF c 1 ![(A : ℚ) / M, (b : ℚ) / M] τ *
        (sg c ![(A : ℚ) / M, (b : ℚ) / M] τ * ee (-((k : ℂ) / M) * (τ : ℂ)))) g ∧
      (∀ n : ℕ, (a n, g n) ∈ jets M A (ee ((b : ℂ) / M)) (k + n)) ∧
      ∃ i : ℤ, a 0 = ee ((b : ℂ) / M) ^ i ∨ a 0 = -ee ((b : ℂ) / M) ^ i := by
  set v := ee ((b : ℂ) / M) with hvd
  set x : Fin 2 → ℚ := ![(A : ℚ) / M, (b : ℚ) / M] with hxd
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hv : ‖v‖ = 1 := by
    rw [hvd, norm_ee, show (b : ℂ) / M = ((b / M : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]; simp
  have hv0 : v ≠ 0 := ee_ne_zero _
  obtain ⟨k, i, σ, U, L, s1, s2, s3, s4⟩ := form_cth hM hv h1 h2
  have key : ∀ τ : ℍ, sg c x τ * ee (-((k : ℂ) / M) * (τ : ℂ)) = σ * v ^ i * U (qv M τ) ∧
      -cF c 1 x τ = i + L (qv M τ) := by
    intro τ
    have hz0 : qv M τ ≠ 0 := Complex.exp_ne_zero _
    have e1 : ee τ = qv M τ ^ M := by
      rw [ee, qv, ← Complex.exp_nat_mul]; congr 1; field_simp
    have e2 : ee (pt x τ) = qv M τ ^ A * v := by
      rw [hvd, ee, ee, qv, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      simp only [pt, hxd, Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      ring
    have e3 : ee (-((k : ℂ) / M) * (τ : ℂ)) = qv M τ ^ (-k) := by
      rw [ee, qv, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    obtain ⟨t1, t2⟩ := s4 _ hz0 (norm_qv_lt hM τ)
    beta_reduce at t1 t2
    constructor
    · rw [sg, e1, e2, e3, t1, zpow_neg]
      have := zpow_ne_zero k hz0
      field_simp
    · rw [← t2, ← e2, ← e1]
      have hc : ¬ ((c • x) 0 ∈ Set.range ((↑) : ℤ → ℚ) ∧ (c • x) 1 ∈ Set.range ((↑) : ℤ → ℚ)) := by
        simpa using hadm.2.2
      have hx : ¬ (x 0 ∈ Set.range ((↑) : ℤ → ℚ) ∧ x 1 ∈ Set.range ((↑) : ℤ → ℚ)) := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        exact hadm.2.2 ⟨⟨c * a, by rw [← ha]; push_cast; ring⟩, ⟨c * b, by rw [← hb]; push_cast; ring⟩⟩
      rw [ee_pt_pow, E_eq hx, E_eq hc, cF]
      have e : (2 : ℂ) * ((kk c : ℤ) : ℂ) = (c : ℂ) - (c : ℂ) ^ 2 := by
        unfold kk
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (exponent_exact hadm.2.1).2
      have e2 : (((c • x) 0 : ℚ) : ℂ) = c * (x 0 : ℂ) := by simp
      have e3 : (c : ℂ) ^ (2 - ((1 : ℕ) : ℤ)) = c := by norm_num
      rw [e2, e3]
      linear_combination (-1 / 2 : ℂ) * e
  have q1 := hasQ_tc s3.dU hM
  have q2 := hasQ_tc (s3.dU.fun_mul s3.dL) hM
  refine ⟨k, fun n => σ * v ^ i * tc U n, fun n => σ * v ^ i * tc (fun z => U z * L z) n + σ * (i * v ^ i) * tc U n,
    ?_, ?_, fun n => ?_, i, ?_⟩
  · simp only [fun τ => (key τ).1]
    exact q1.const_mul _
  · have := (q2.const_mul (σ * v ^ i)).add (q1.const_mul (σ * (i * v ^ i)))
    convert this using 2 with τ
    rw [(key τ).1, (key τ).2]
    ring
  · have g : (σ * v ^ i, σ * (i * v ^ i)) ∈ jets M A v k := by
      rcases s1 with rfl | rfl
      · simpa using gen_mem s2
      · simpa using neg_mem (gen_mem (v := v) s2)
    exact dm_mem hv0 g (s3.mem n)
  · rcases s1 with rfl | rfl <;> simp [tc_zero, s3.U0]
end GlobalTheory.SiegTwo
