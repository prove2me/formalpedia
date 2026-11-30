-- Prove2me | solution 1 for HardyCapset20261020.Cert.case011_finite16_16
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-10-21T02:34:13.497184+00:00
-- url     : https://prove2.me/submissions/ef118af0-3b47-48c5-aaf9-1ebccad77da2

import Definitions.hex_e6.hex_c5.Def_HardyCapsetEvaluationData011V420261021
import Theorems.hex_87.hex_2b.Thm_HardyCapset20261020_Cert_fast_baseline_lookup
import Definitions.hex_e3.hex_67.Def_HardyCapsetCertificate01120261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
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
attribute [cbv_opaque] HardyCapset20261020.Cert.certificate011
open HardyCapset20261020 HardyCapset20261020.Cert
@[cbv_eval] private theorem evaluation_normal : certificate011.normal = (evaluationDataV4011_normal : Nat) := rfl
@[cbv_eval] private theorem evaluation_level : certificate011.level = (evaluationDataV4011_level : Nat) := rfl
@[cbv_eval] private theorem evaluation_pool : certificate011.pool = (evaluationDataV4011_pool : Array Nat) := rfl
@[cbv_eval] private theorem evaluation_denominator : certificate011.denominator = (evaluationDataV4011_denominator : Nat) := rfl
@[cbv_eval] private theorem evaluation_rows : certificate011.rows = (evaluationDataV4011_rows : Array Row) := rfl
@[cbv_eval] private theorem evaluation_coverRows : certificate011.coverRows = (evaluationDataV4011_coverRows : Array (Array Nat)) := rfl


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

private theorem interval_checked :
    (List.range 16).all (fun k => ((if 256+k < certificate011.rows.size then rowB certificate011 certificate011.rows[256+k]! else true) &&
    (if 256+k < certificate011.pool.size then localCoverB certificate011 (256+k) else true))) = true := by
  decide_cbv
theorem solution (j : Fin 16) :
    ((if 256+j.val < certificate011.rows.size then rowB certificate011 certificate011.rows[256+j.val]! else true) &&
    (if 256+j.val < certificate011.pool.size then localCoverB certificate011 (256+j.val) else true)) = true := by
  exact List.all_eq_true.mp interval_checked j.val (List.mem_range.mpr j.isLt)
#print axioms solution
