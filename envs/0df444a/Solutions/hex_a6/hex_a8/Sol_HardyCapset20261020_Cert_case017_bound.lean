-- Prove2me | solution 1 for HardyCapset20261020.Cert.case017_bound
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-10-21T02:47:26.069202+00:00
-- url     : https://prove2.me/submissions/d92dc3de-941a-43c8-a7f6-6000f213c507

import Theorems.hex_47.hex_e5.Thm_HardyCapset20261020_Cert_case017_finite32_0
import Theorems.hex_0b.hex_52.Thm_HardyCapset20261020_Cert_case017_finite32_1
import Theorems.hex_bc.hex_1b.Thm_HardyCapset20261020_Cert_case017_finite32_2
import Theorems.hex_52.hex_9f.Thm_HardyCapset20261020_Cert_case017_finite32_3
import Theorems.hex_44.hex_d8.Thm_HardyCapset20261020_Cert_case017_finite32_4
import Theorems.hex_0c.hex_d8.Thm_HardyCapset20261020_Cert_case017_finite32_5
import Theorems.hex_17.hex_7b.Thm_HardyCapset20261020_Cert_case017_finite32_6
import Theorems.hex_5b.hex_db.Thm_HardyCapset20261020_Cert_case017_finite32_7
import Theorems.hex_15.hex_4b.Thm_HardyCapset20261020_Cert_case017_finite32_8
import Theorems.hex_08.hex_47.Thm_HardyCapset20261020_Cert_case017_finite32_9
import Definitions.hex_7b.hex_71.Def_HardyCapsetEvaluationData017V420261021
import Theorems.hex_87.hex_2b.Thm_HardyCapset20261020_Cert_fast_baseline_lookup
import Definitions.hex_fc.hex_2f.Def_HardyCapsetCertificate01720261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Theorems.hex_d6.hex_e0.Thm_HardyCapset20261020_Cert_case017_blockers0
import Theorems.hex_d3.hex_c0.Thm_HardyCapset20261020_Cert_case017_blockers1
import Theorems.hex_4b.hex_ae.Thm_HardyCapset20261020_Cert_boolean_check_completion_bound
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option cbv.maxSteps 1000000000
set_option autoImplicit false
namespace HardyCapset20261020.Cert
private theorem range_list_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

@[cbv_eval] theorem dotCode_list (n q : ℕ) :
    dotCode n q = (((List.range 8).map (fun i => digit n i * digit q i)).sum % 3) := by
  unfold dotCode natDot
  rw [range_list_sum, ← Fin.sum_univ_eq_sum_range]

@[cbv_eval] theorem coefficient_list (r : Row) (j : ℕ) :
    coefficient r j = ((List.range r.vars.size).map
      (fun k => if entry r.vars k = j then entry r.coeff k else 0)).sum := by
  unfold coefficient
  rw [range_list_sum, ← Fin.sum_univ_eq_sum_range]

@[cbv_eval] theorem cost_list (c : Certificate) :
    cost c = ((List.range c.rows.size).map
      (fun k => c.rows[k]!.weight * c.rows[k]!.bound)).sum := by
  unfold cost
  rw [range_list_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp [k.isLt]
end HardyCapset20261020.Cert
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
-- Keep arithmetic operations intact until their arguments are values. The
-- built-in literal evaluators then return kernel-checked equality proofs.
attribute [cbv_opaque] Nat.add Nat.mul Nat.sub Nat.ble
namespace HardyCapset20261020.Cert
@[cbv_eval] theorem decide_le_nat (a b : Nat) : decide (a ≤ b) = a.ble b := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Nat.ble_eq]
@[cbv_eval] theorem decide_lt_nat (a b : Nat) : decide (a < b) = a.succ.ble b := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Nat.ble_eq, Nat.succ_le_iff]
end HardyCapset20261020.Cert
namespace HardyCapset20261020.Cert
private theorem evaluation_base_size : baseArray.size = 512 := by decide_cbv
attribute [cbv_eval] fast_baseline_lookup evaluation_base_size
attribute [cbv_opaque] baseArray
end HardyCapset20261020.Cert
attribute [cbv_opaque] HardyCapset20261020.Cert.certificate017
open HardyCapset20261020 HardyCapset20261020.Cert
@[cbv_eval] private theorem evaluation_normal : certificate017.normal = (evaluationDataV4017_normal : Nat) := rfl
@[cbv_eval] private theorem evaluation_level : certificate017.level = (evaluationDataV4017_level : Nat) := rfl
@[cbv_eval] private theorem evaluation_pool : certificate017.pool = (evaluationDataV4017_pool : Array Nat) := rfl
@[cbv_eval] private theorem evaluation_denominator : certificate017.denominator = (evaluationDataV4017_denominator : Nat) := rfl
@[cbv_eval] private theorem evaluation_rows : certificate017.rows = (evaluationDataV4017_rows : Array Row) := rfl
@[cbv_eval] private theorem evaluation_coverRows : certificate017.coverRows = (evaluationDataV4017_coverRows : Array (Array Nat)) := rfl


set_option autoImplicit false
namespace HardyCapset20261020.Cert
attribute [-cbv_eval] cost_list
@[cbv_eval] theorem cost_fold (c : Certificate) :
    cost c = (c.rows.toList.map (fun r => r.weight * r.bound)).sum := by
  have h (a : Array Row) : (List.range a.size).map (fun i => a[i]!) = a.toList := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : i < a.size := by simpa using h₂
      simp only [List.getElem_map, List.getElem_range]
      simpa only [Array.getElem_toList] using getElem!_pos a i hi
  rw [cost_list, ← h c.rows, List.map_map]
  rfl
end HardyCapset20261020.Cert
private theorem all_blocks : (List.range 6561).all
    (fun q => blockB certificate017 q certificate017.blockers[q]!) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have hq' : q < 6561 := List.mem_range.mp hq
  by_cases h : q < 3328
  · simpa only [Nat.zero_add] using case017_blockers0 ⟨q,h⟩
  · have hle : 3328 ≤ q := by omega
    simpa only [Nat.add_sub_of_le hle] using
      case017_blockers1 ⟨q-3328,by omega⟩
private theorem finite_checks (q : Nat) (hq : q < 293) :
    ((if q < certificate017.rows.size then rowB certificate017 certificate017.rows[q]! else true) &&
    (if q < certificate017.pool.size then localCoverB certificate017 q else true)) = true := by
  by_cases h0 : q < 32
  · simpa only [Nat.zero_add] using case017_finite32_0 ⟨q,by omega⟩
  by_cases h1 : q < 64
  · have he : 32+(q-32) = q := by omega
    simpa only [he] using case017_finite32_1 ⟨q-32,by omega⟩
  by_cases h2 : q < 96
  · have he : 64+(q-64) = q := by omega
    simpa only [he] using case017_finite32_2 ⟨q-64,by omega⟩
  by_cases h3 : q < 128
  · have he : 96+(q-96) = q := by omega
    simpa only [he] using case017_finite32_3 ⟨q-96,by omega⟩
  by_cases h4 : q < 160
  · have he : 128+(q-128) = q := by omega
    simpa only [he] using case017_finite32_4 ⟨q-128,by omega⟩
  by_cases h5 : q < 192
  · have he : 160+(q-160) = q := by omega
    simpa only [he] using case017_finite32_5 ⟨q-160,by omega⟩
  by_cases h6 : q < 224
  · have he : 192+(q-192) = q := by omega
    simpa only [he] using case017_finite32_6 ⟨q-192,by omega⟩
  by_cases h7 : q < 256
  · have he : 224+(q-224) = q := by omega
    simpa only [he] using case017_finite32_7 ⟨q-224,by omega⟩
  by_cases h8 : q < 288
  · have he : 256+(q-256) = q := by omega
    simpa only [he] using case017_finite32_8 ⟨q-256,by omega⟩
  have he : 288+(q-288) = q := by omega
  simpa only [he] using case017_finite32_9 ⟨q-288,by omega⟩

private theorem finite_row_size : certificate017.rows.size = 230 := by
  rw [evaluation_rows]
  rfl
private theorem finite_pool_size : certificate017.pool.size = 293 := by
  rw [evaluation_pool]
  rfl
private theorem rows_check : certificate017.rows.toList.all (rowB certificate017) = true := by
  apply List.all_eq_true.mpr
  intro row hrow
  obtain ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hrow)
  have hj' : j < 230 := by simpa only [finite_row_size] using hj
  have h := (Bool.and_eq_true_iff.mp (finite_checks j (by omega))).1
  rw [if_pos hj, getElem!_pos certificate017.rows j hj, he] at h
  exact h
private theorem covers_check : (List.range certificate017.pool.size).all (localCoverB certificate017) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hj'' : j < 293 := by simpa only [finite_pool_size] using hj'
  have h := (Bool.and_eq_true_iff.mp (finite_checks j (by omega))).2
  simpa only [if_pos hj'] using h

private theorem evaluated_cost : cost certificate017 = 156000124 := by
  rw [cost_fold, evaluation_rows]
  rfl
private theorem evaluated_deleted : deletedCount certificate017 = 156 := by
  decide_cbv
private theorem cost_check : decide (cost certificate017 < certificate017.denominator * (deletedCount certificate017+1)) = true := by
  rw [evaluated_cost, evaluated_deleted, evaluation_denominator]
  decide_cbv
theorem solution : CompletionBound (decode 36) (1 : ZMod 3) := by
  have hs : certificate017.blockers.size = 6561 := by
    simp only [certificate017, binaryBlockers, Array.size_ofFn]
  have hb : CompletionBound (decode certificate017.normal) certificate017.level := by
    apply boolean_check_completion_bound
    unfold verifyB
    rw [hs, all_blocks, rows_check, covers_check, cost_check]
    decide_cbv
  exact hb
#print axioms solution
