-- Prove2me | solution 1 for HardyCapset20261020.Cert.case028_bound
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-10-21T05:59:09.702981+00:00
-- url     : https://prove2.me/submissions/a4c76897-f64b-4f3c-97fc-0b99fc553d52

import Theorems.hex_79.hex_30.Thm_HardyCapset20261020_Cert_case028_finite4_0
import Theorems.hex_97.hex_87.Thm_HardyCapset20261020_Cert_case028_finite4_1
import Theorems.hex_76.hex_33.Thm_HardyCapset20261020_Cert_case028_finite4_2
import Theorems.hex_55.hex_a5.Thm_HardyCapset20261020_Cert_case028_finite4_3
import Theorems.hex_de.hex_b9.Thm_HardyCapset20261020_Cert_case028_finite4_4
import Theorems.hex_c3.hex_8f.Thm_HardyCapset20261020_Cert_case028_finite4_5
import Theorems.hex_0d.hex_88.Thm_HardyCapset20261020_Cert_case028_finite4_6
import Theorems.hex_e6.hex_2a.Thm_HardyCapset20261020_Cert_case028_finite4_7
import Theorems.hex_74.hex_44.Thm_HardyCapset20261020_Cert_case028_finite4_8
import Theorems.hex_9f.hex_0c.Thm_HardyCapset20261020_Cert_case028_finite4_9
import Theorems.hex_11.hex_e8.Thm_HardyCapset20261020_Cert_case028_finite4_10
import Theorems.hex_e3.hex_00.Thm_HardyCapset20261020_Cert_case028_finite4_11
import Theorems.hex_51.hex_37.Thm_HardyCapset20261020_Cert_case028_finite4_12
import Theorems.hex_5b.hex_a9.Thm_HardyCapset20261020_Cert_case028_finite4_13
import Theorems.hex_f6.hex_c2.Thm_HardyCapset20261020_Cert_case028_finite4_14
import Theorems.hex_e8.hex_5c.Thm_HardyCapset20261020_Cert_case028_finite4_15
import Theorems.hex_95.hex_1a.Thm_HardyCapset20261020_Cert_case028_finite4_16
import Theorems.hex_98.hex_e0.Thm_HardyCapset20261020_Cert_case028_finite4_17
import Theorems.hex_c4.hex_b9.Thm_HardyCapset20261020_Cert_case028_finite4_18
import Theorems.hex_99.hex_8c.Thm_HardyCapset20261020_Cert_case028_finite4_19
import Theorems.hex_ac.hex_69.Thm_HardyCapset20261020_Cert_case028_finite4_20
import Theorems.hex_fc.hex_48.Thm_HardyCapset20261020_Cert_case028_finite4_21
import Theorems.hex_e1.hex_9e.Thm_HardyCapset20261020_Cert_case028_finite4_22
import Theorems.hex_3b.hex_9f.Thm_HardyCapset20261020_Cert_case028_finite4_23
import Theorems.hex_02.hex_23.Thm_HardyCapset20261020_Cert_case028_finite4_24
import Theorems.hex_b7.hex_f3.Thm_HardyCapset20261020_Cert_case028_finite4_25
import Theorems.hex_e9.hex_7f.Thm_HardyCapset20261020_Cert_case028_finite4_26
import Theorems.hex_59.hex_ff.Thm_HardyCapset20261020_Cert_case028_finite4_27
import Theorems.hex_b5.hex_a9.Thm_HardyCapset20261020_Cert_case028_finite4_28
import Theorems.hex_a9.hex_cb.Thm_HardyCapset20261020_Cert_case028_finite4_29
import Theorems.hex_a7.hex_e5.Thm_HardyCapset20261020_Cert_case028_finite4_30
import Theorems.hex_40.hex_39.Thm_HardyCapset20261020_Cert_case028_finite4_31
import Theorems.hex_ef.hex_d5.Thm_HardyCapset20261020_Cert_case028_finite4_32
import Theorems.hex_d5.hex_38.Thm_HardyCapset20261020_Cert_case028_finite4_33
import Theorems.hex_f2.hex_12.Thm_HardyCapset20261020_Cert_case028_finite4_34
import Theorems.hex_e1.hex_a6.Thm_HardyCapset20261020_Cert_case028_finite4_35
import Theorems.hex_ff.hex_8d.Thm_HardyCapset20261020_Cert_case028_finite4_36
import Theorems.hex_0f.hex_cd.Thm_HardyCapset20261020_Cert_case028_finite4_37
import Theorems.hex_77.hex_ba.Thm_HardyCapset20261020_Cert_case028_finite4_38
import Theorems.hex_5c.hex_e4.Thm_HardyCapset20261020_Cert_case028_finite4_39
import Theorems.hex_3a.hex_a1.Thm_HardyCapset20261020_Cert_case028_finite4_40
import Theorems.hex_c2.hex_b1.Thm_HardyCapset20261020_Cert_case028_finite4_41
import Theorems.hex_a5.hex_d4.Thm_HardyCapset20261020_Cert_case028_finite4_42
import Theorems.hex_88.hex_fc.Thm_HardyCapset20261020_Cert_case028_finite4_43
import Theorems.hex_9b.hex_db.Thm_HardyCapset20261020_Cert_case028_finite4_44
import Theorems.hex_30.hex_29.Thm_HardyCapset20261020_Cert_case028_finite4_45
import Theorems.hex_e1.hex_6f.Thm_HardyCapset20261020_Cert_case028_finite4_46
import Theorems.hex_6c.hex_8f.Thm_HardyCapset20261020_Cert_case028_finite4_47
import Theorems.hex_30.hex_8e.Thm_HardyCapset20261020_Cert_case028_finite4_48
import Theorems.hex_aa.hex_61.Thm_HardyCapset20261020_Cert_case028_finite4_49
import Theorems.hex_da.hex_3b.Thm_HardyCapset20261020_Cert_case028_finite4_50
import Theorems.hex_15.hex_7d.Thm_HardyCapset20261020_Cert_case028_finite4_51
import Theorems.hex_aa.hex_65.Thm_HardyCapset20261020_Cert_case028_finite4_52
import Theorems.hex_ee.hex_88.Thm_HardyCapset20261020_Cert_case028_finite4_53
import Theorems.hex_dc.hex_eb.Thm_HardyCapset20261020_Cert_case028_finite4_54
import Theorems.hex_75.hex_d6.Thm_HardyCapset20261020_Cert_case028_finite4_55
import Theorems.hex_f9.hex_91.Thm_HardyCapset20261020_Cert_case028_finite4_56
import Theorems.hex_02.hex_93.Thm_HardyCapset20261020_Cert_case028_finite4_57
import Theorems.hex_fe.hex_75.Thm_HardyCapset20261020_Cert_case028_finite4_58
import Theorems.hex_2b.hex_27.Thm_HardyCapset20261020_Cert_case028_finite4_59
import Theorems.hex_80.hex_2d.Thm_HardyCapset20261020_Cert_case028_finite4_60
import Theorems.hex_79.hex_eb.Thm_HardyCapset20261020_Cert_case028_finite4_61
import Theorems.hex_78.hex_5a.Thm_HardyCapset20261020_Cert_case028_finite4_62
import Theorems.hex_db.hex_f9.Thm_HardyCapset20261020_Cert_case028_finite4_63
import Theorems.hex_8d.hex_b9.Thm_HardyCapset20261020_Cert_case028_finite4_64
import Theorems.hex_7c.hex_7a.Thm_HardyCapset20261020_Cert_case028_finite4_65
import Theorems.hex_f5.hex_ec.Thm_HardyCapset20261020_Cert_case028_finite4_66
import Theorems.hex_8f.hex_c2.Thm_HardyCapset20261020_Cert_case028_finite4_67
import Theorems.hex_99.hex_1d.Thm_HardyCapset20261020_Cert_case028_finite4_68
import Theorems.hex_f9.hex_2f.Thm_HardyCapset20261020_Cert_case028_finite4_69
import Theorems.hex_0b.hex_ca.Thm_HardyCapset20261020_Cert_case028_finite4_70
import Theorems.hex_c3.hex_9d.Thm_HardyCapset20261020_Cert_case028_finite4_71
import Theorems.hex_f1.hex_74.Thm_HardyCapset20261020_Cert_case028_finite4_72
import Theorems.hex_68.hex_c2.Thm_HardyCapset20261020_Cert_case028_finite4_73
import Theorems.hex_6a.hex_b5.Thm_HardyCapset20261020_Cert_case028_finite4_74
import Theorems.hex_ea.hex_62.Thm_HardyCapset20261020_Cert_case028_finite4_75
import Theorems.hex_33.hex_27.Thm_HardyCapset20261020_Cert_case028_finite4_76
import Theorems.hex_33.hex_5f.Thm_HardyCapset20261020_Cert_case028_finite4_77
import Theorems.hex_3e.hex_7d.Thm_HardyCapset20261020_Cert_case028_finite4_78
import Theorems.hex_de.hex_28.Thm_HardyCapset20261020_Cert_case028_finite4_79
import Theorems.hex_31.hex_81.Thm_HardyCapset20261020_Cert_case028_finite4_80
import Theorems.hex_3b.hex_7f.Thm_HardyCapset20261020_Cert_case028_finite4_81
import Theorems.hex_a8.hex_1a.Thm_HardyCapset20261020_Cert_case028_finite4_82
import Theorems.hex_1d.hex_4c.Thm_HardyCapset20261020_Cert_case028_finite4_83
import Theorems.hex_8b.hex_f6.Thm_HardyCapset20261020_Cert_case028_finite4_84
import Theorems.hex_93.hex_60.Thm_HardyCapset20261020_Cert_case028_finite4_85
import Theorems.hex_a8.hex_f4.Thm_HardyCapset20261020_Cert_case028_finite4_86
import Theorems.hex_26.hex_58.Thm_HardyCapset20261020_Cert_case028_finite4_87
import Theorems.hex_fa.hex_18.Thm_HardyCapset20261020_Cert_case028_finite4_88
import Theorems.hex_3e.hex_f1.Thm_HardyCapset20261020_Cert_case028_finite4_89
import Theorems.hex_a5.hex_06.Thm_HardyCapset20261020_Cert_case028_finite4_90
import Theorems.hex_f9.hex_cf.Thm_HardyCapset20261020_Cert_case028_finite4_91
import Theorems.hex_5e.hex_a1.Thm_HardyCapset20261020_Cert_case028_finite4_92
import Theorems.hex_13.hex_54.Thm_HardyCapset20261020_Cert_case028_finite4_93
import Theorems.hex_92.hex_84.Thm_HardyCapset20261020_Cert_case028_finite4_94
import Theorems.hex_ce.hex_6c.Thm_HardyCapset20261020_Cert_case028_finite4_95
import Theorems.hex_32.hex_e7.Thm_HardyCapset20261020_Cert_case028_finite4_96
import Theorems.hex_29.hex_29.Thm_HardyCapset20261020_Cert_case028_finite4_97
import Theorems.hex_79.hex_d3.Thm_HardyCapset20261020_Cert_case028_finite4_98
import Theorems.hex_86.hex_5a.Thm_HardyCapset20261020_Cert_case028_finite4_99
import Theorems.hex_d2.hex_e1.Thm_HardyCapset20261020_Cert_case028_finite4_100
import Theorems.hex_7a.hex_cf.Thm_HardyCapset20261020_Cert_case028_finite4_101
import Theorems.hex_22.hex_4c.Thm_HardyCapset20261020_Cert_case028_finite4_102
import Theorems.hex_ac.hex_0e.Thm_HardyCapset20261020_Cert_case028_finite4_103
import Theorems.hex_84.hex_c3.Thm_HardyCapset20261020_Cert_case028_finite4_104
import Theorems.hex_4f.hex_32.Thm_HardyCapset20261020_Cert_case028_finite4_105
import Theorems.hex_79.hex_f0.Thm_HardyCapset20261020_Cert_case028_finite4_106
import Theorems.hex_8b.hex_ef.Thm_HardyCapset20261020_Cert_case028_finite4_107
import Theorems.hex_5b.hex_de.Thm_HardyCapset20261020_Cert_case028_finite4_108
import Theorems.hex_2c.hex_b1.Thm_HardyCapset20261020_Cert_case028_finite4_109
import Theorems.hex_a4.hex_9d.Thm_HardyCapset20261020_Cert_case028_finite4_110
import Theorems.hex_9c.hex_25.Thm_HardyCapset20261020_Cert_case028_finite4_111
import Theorems.hex_37.hex_a4.Thm_HardyCapset20261020_Cert_case028_finite4_112
import Theorems.hex_ae.hex_d4.Thm_HardyCapset20261020_Cert_case028_finite4_113
import Theorems.hex_7b.hex_e4.Thm_HardyCapset20261020_Cert_case028_finite4_114
import Theorems.hex_c8.hex_fa.Thm_HardyCapset20261020_Cert_case028_finite4_115
import Theorems.hex_37.hex_0c.Thm_HardyCapset20261020_Cert_case028_finite4_116
import Theorems.hex_31.hex_d5.Thm_HardyCapset20261020_Cert_case028_finite4_117
import Theorems.hex_9f.hex_78.Thm_HardyCapset20261020_Cert_case028_finite4_118
import Theorems.hex_78.hex_96.Thm_HardyCapset20261020_Cert_case028_finite4_119
import Theorems.hex_33.hex_42.Thm_HardyCapset20261020_Cert_case028_finite4_120
import Theorems.hex_ed.hex_57.Thm_HardyCapset20261020_Cert_case028_finite4_121
import Theorems.hex_d2.hex_49.Thm_HardyCapset20261020_Cert_case028_finite4_122
import Theorems.hex_11.hex_ac.Thm_HardyCapset20261020_Cert_case028_finite4_123
import Theorems.hex_3c.hex_0c.Thm_HardyCapset20261020_Cert_case028_finite4_124
import Theorems.hex_b2.hex_29.Thm_HardyCapset20261020_Cert_case028_finite4_125
import Theorems.hex_cc.hex_3d.Thm_HardyCapset20261020_Cert_case028_finite4_126
import Theorems.hex_7f.hex_1d.Thm_HardyCapset20261020_Cert_case028_finite4_127
import Theorems.hex_f9.hex_67.Thm_HardyCapset20261020_Cert_case028_finite4_128
import Theorems.hex_0d.hex_58.Thm_HardyCapset20261020_Cert_case028_finite4_129
import Theorems.hex_ff.hex_db.Thm_HardyCapset20261020_Cert_case028_finite4_130
import Theorems.hex_f6.hex_ae.Thm_HardyCapset20261020_Cert_case028_finite4_131
import Theorems.hex_25.hex_66.Thm_HardyCapset20261020_Cert_case028_finite4_132
import Theorems.hex_c2.hex_a9.Thm_HardyCapset20261020_Cert_case028_finite4_133
import Theorems.hex_4d.hex_b9.Thm_HardyCapset20261020_Cert_case028_finite4_134
import Theorems.hex_c0.hex_8c.Thm_HardyCapset20261020_Cert_case028_finite4_135
import Theorems.hex_fd.hex_d2.Thm_HardyCapset20261020_Cert_case028_finite4_136
import Theorems.hex_1e.hex_20.Thm_HardyCapset20261020_Cert_case028_finite4_137
import Theorems.hex_31.hex_ad.Thm_HardyCapset20261020_Cert_case028_finite4_138
import Theorems.hex_ed.hex_cc.Thm_HardyCapset20261020_Cert_case028_finite4_139
import Theorems.hex_f1.hex_90.Thm_HardyCapset20261020_Cert_case028_finite4_140
import Theorems.hex_27.hex_eb.Thm_HardyCapset20261020_Cert_case028_finite4_141
import Theorems.hex_03.hex_fa.Thm_HardyCapset20261020_Cert_case028_finite4_142
import Theorems.hex_a5.hex_9b.Thm_HardyCapset20261020_Cert_case028_finite4_143
import Theorems.hex_43.hex_f9.Thm_HardyCapset20261020_Cert_case028_finite4_144
import Theorems.hex_2a.hex_f0.Thm_HardyCapset20261020_Cert_case028_finite4_145
import Theorems.hex_01.hex_76.Thm_HardyCapset20261020_Cert_case028_finite4_146
import Theorems.hex_38.hex_06.Thm_HardyCapset20261020_Cert_case028_finite4_147
import Theorems.hex_e7.hex_d0.Thm_HardyCapset20261020_Cert_case028_finite4_148
import Theorems.hex_cb.hex_ef.Thm_HardyCapset20261020_Cert_case028_finite4_149
import Definitions.hex_ab.hex_26.Def_HardyCapsetEvaluationData028V420261021
import Theorems.hex_87.hex_2b.Thm_HardyCapset20261020_Cert_fast_baseline_lookup
import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Theorems.hex_46.hex_08.Thm_HardyCapset20261020_Cert_case028_blockers0
import Theorems.hex_e4.hex_22.Thm_HardyCapset20261020_Cert_case028_blockers1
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
attribute [cbv_opaque] HardyCapset20261020.Cert.certificate028
open HardyCapset20261020 HardyCapset20261020.Cert
@[cbv_eval] private theorem evaluation_normal : certificate028.normal = (evaluationDataV4028_normal : Nat) := rfl
@[cbv_eval] private theorem evaluation_level : certificate028.level = (evaluationDataV4028_level : Nat) := rfl
@[cbv_eval] private theorem evaluation_pool : certificate028.pool = (evaluationDataV4028_pool : Array Nat) := rfl
@[cbv_eval] private theorem evaluation_denominator : certificate028.denominator = (evaluationDataV4028_denominator : Nat) := rfl
@[cbv_eval] private theorem evaluation_rows : certificate028.rows = (evaluationDataV4028_rows : Array Row) := rfl
@[cbv_eval] private theorem evaluation_coverRows : certificate028.coverRows = (evaluationDataV4028_coverRows : Array (Array Nat)) := rfl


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
    (fun q => blockB certificate028 q certificate028.blockers[q]!) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have hq' : q < 6561 := List.mem_range.mp hq
  by_cases h : q < 3328
  · simpa only [Nat.zero_add] using case028_blockers0 ⟨q,h⟩
  · have hle : 3328 ≤ q := by omega
    simpa only [Nat.add_sub_of_le hle] using
      case028_blockers1 ⟨q-3328,by omega⟩
private theorem finite_checks (q : Nat) (hq : q < 600) :
    ((if q < certificate028.rows.size then rowB certificate028 certificate028.rows[q]! else true) &&
    (if q < certificate028.pool.size then localCoverB certificate028 q else true)) = true := by
  by_cases h0 : q < 4
  · simpa only [Nat.zero_add] using case028_finite4_0 ⟨q,by omega⟩
  by_cases h1 : q < 8
  · have he : 4+(q-4) = q := by omega
    simpa only [he] using case028_finite4_1 ⟨q-4,by omega⟩
  by_cases h2 : q < 12
  · have he : 8+(q-8) = q := by omega
    simpa only [he] using case028_finite4_2 ⟨q-8,by omega⟩
  by_cases h3 : q < 16
  · have he : 12+(q-12) = q := by omega
    simpa only [he] using case028_finite4_3 ⟨q-12,by omega⟩
  by_cases h4 : q < 20
  · have he : 16+(q-16) = q := by omega
    simpa only [he] using case028_finite4_4 ⟨q-16,by omega⟩
  by_cases h5 : q < 24
  · have he : 20+(q-20) = q := by omega
    simpa only [he] using case028_finite4_5 ⟨q-20,by omega⟩
  by_cases h6 : q < 28
  · have he : 24+(q-24) = q := by omega
    simpa only [he] using case028_finite4_6 ⟨q-24,by omega⟩
  by_cases h7 : q < 32
  · have he : 28+(q-28) = q := by omega
    simpa only [he] using case028_finite4_7 ⟨q-28,by omega⟩
  by_cases h8 : q < 36
  · have he : 32+(q-32) = q := by omega
    simpa only [he] using case028_finite4_8 ⟨q-32,by omega⟩
  by_cases h9 : q < 40
  · have he : 36+(q-36) = q := by omega
    simpa only [he] using case028_finite4_9 ⟨q-36,by omega⟩
  by_cases h10 : q < 44
  · have he : 40+(q-40) = q := by omega
    simpa only [he] using case028_finite4_10 ⟨q-40,by omega⟩
  by_cases h11 : q < 48
  · have he : 44+(q-44) = q := by omega
    simpa only [he] using case028_finite4_11 ⟨q-44,by omega⟩
  by_cases h12 : q < 52
  · have he : 48+(q-48) = q := by omega
    simpa only [he] using case028_finite4_12 ⟨q-48,by omega⟩
  by_cases h13 : q < 56
  · have he : 52+(q-52) = q := by omega
    simpa only [he] using case028_finite4_13 ⟨q-52,by omega⟩
  by_cases h14 : q < 60
  · have he : 56+(q-56) = q := by omega
    simpa only [he] using case028_finite4_14 ⟨q-56,by omega⟩
  by_cases h15 : q < 64
  · have he : 60+(q-60) = q := by omega
    simpa only [he] using case028_finite4_15 ⟨q-60,by omega⟩
  by_cases h16 : q < 68
  · have he : 64+(q-64) = q := by omega
    simpa only [he] using case028_finite4_16 ⟨q-64,by omega⟩
  by_cases h17 : q < 72
  · have he : 68+(q-68) = q := by omega
    simpa only [he] using case028_finite4_17 ⟨q-68,by omega⟩
  by_cases h18 : q < 76
  · have he : 72+(q-72) = q := by omega
    simpa only [he] using case028_finite4_18 ⟨q-72,by omega⟩
  by_cases h19 : q < 80
  · have he : 76+(q-76) = q := by omega
    simpa only [he] using case028_finite4_19 ⟨q-76,by omega⟩
  by_cases h20 : q < 84
  · have he : 80+(q-80) = q := by omega
    simpa only [he] using case028_finite4_20 ⟨q-80,by omega⟩
  by_cases h21 : q < 88
  · have he : 84+(q-84) = q := by omega
    simpa only [he] using case028_finite4_21 ⟨q-84,by omega⟩
  by_cases h22 : q < 92
  · have he : 88+(q-88) = q := by omega
    simpa only [he] using case028_finite4_22 ⟨q-88,by omega⟩
  by_cases h23 : q < 96
  · have he : 92+(q-92) = q := by omega
    simpa only [he] using case028_finite4_23 ⟨q-92,by omega⟩
  by_cases h24 : q < 100
  · have he : 96+(q-96) = q := by omega
    simpa only [he] using case028_finite4_24 ⟨q-96,by omega⟩
  by_cases h25 : q < 104
  · have he : 100+(q-100) = q := by omega
    simpa only [he] using case028_finite4_25 ⟨q-100,by omega⟩
  by_cases h26 : q < 108
  · have he : 104+(q-104) = q := by omega
    simpa only [he] using case028_finite4_26 ⟨q-104,by omega⟩
  by_cases h27 : q < 112
  · have he : 108+(q-108) = q := by omega
    simpa only [he] using case028_finite4_27 ⟨q-108,by omega⟩
  by_cases h28 : q < 116
  · have he : 112+(q-112) = q := by omega
    simpa only [he] using case028_finite4_28 ⟨q-112,by omega⟩
  by_cases h29 : q < 120
  · have he : 116+(q-116) = q := by omega
    simpa only [he] using case028_finite4_29 ⟨q-116,by omega⟩
  by_cases h30 : q < 124
  · have he : 120+(q-120) = q := by omega
    simpa only [he] using case028_finite4_30 ⟨q-120,by omega⟩
  by_cases h31 : q < 128
  · have he : 124+(q-124) = q := by omega
    simpa only [he] using case028_finite4_31 ⟨q-124,by omega⟩
  by_cases h32 : q < 132
  · have he : 128+(q-128) = q := by omega
    simpa only [he] using case028_finite4_32 ⟨q-128,by omega⟩
  by_cases h33 : q < 136
  · have he : 132+(q-132) = q := by omega
    simpa only [he] using case028_finite4_33 ⟨q-132,by omega⟩
  by_cases h34 : q < 140
  · have he : 136+(q-136) = q := by omega
    simpa only [he] using case028_finite4_34 ⟨q-136,by omega⟩
  by_cases h35 : q < 144
  · have he : 140+(q-140) = q := by omega
    simpa only [he] using case028_finite4_35 ⟨q-140,by omega⟩
  by_cases h36 : q < 148
  · have he : 144+(q-144) = q := by omega
    simpa only [he] using case028_finite4_36 ⟨q-144,by omega⟩
  by_cases h37 : q < 152
  · have he : 148+(q-148) = q := by omega
    simpa only [he] using case028_finite4_37 ⟨q-148,by omega⟩
  by_cases h38 : q < 156
  · have he : 152+(q-152) = q := by omega
    simpa only [he] using case028_finite4_38 ⟨q-152,by omega⟩
  by_cases h39 : q < 160
  · have he : 156+(q-156) = q := by omega
    simpa only [he] using case028_finite4_39 ⟨q-156,by omega⟩
  by_cases h40 : q < 164
  · have he : 160+(q-160) = q := by omega
    simpa only [he] using case028_finite4_40 ⟨q-160,by omega⟩
  by_cases h41 : q < 168
  · have he : 164+(q-164) = q := by omega
    simpa only [he] using case028_finite4_41 ⟨q-164,by omega⟩
  by_cases h42 : q < 172
  · have he : 168+(q-168) = q := by omega
    simpa only [he] using case028_finite4_42 ⟨q-168,by omega⟩
  by_cases h43 : q < 176
  · have he : 172+(q-172) = q := by omega
    simpa only [he] using case028_finite4_43 ⟨q-172,by omega⟩
  by_cases h44 : q < 180
  · have he : 176+(q-176) = q := by omega
    simpa only [he] using case028_finite4_44 ⟨q-176,by omega⟩
  by_cases h45 : q < 184
  · have he : 180+(q-180) = q := by omega
    simpa only [he] using case028_finite4_45 ⟨q-180,by omega⟩
  by_cases h46 : q < 188
  · have he : 184+(q-184) = q := by omega
    simpa only [he] using case028_finite4_46 ⟨q-184,by omega⟩
  by_cases h47 : q < 192
  · have he : 188+(q-188) = q := by omega
    simpa only [he] using case028_finite4_47 ⟨q-188,by omega⟩
  by_cases h48 : q < 196
  · have he : 192+(q-192) = q := by omega
    simpa only [he] using case028_finite4_48 ⟨q-192,by omega⟩
  by_cases h49 : q < 200
  · have he : 196+(q-196) = q := by omega
    simpa only [he] using case028_finite4_49 ⟨q-196,by omega⟩
  by_cases h50 : q < 204
  · have he : 200+(q-200) = q := by omega
    simpa only [he] using case028_finite4_50 ⟨q-200,by omega⟩
  by_cases h51 : q < 208
  · have he : 204+(q-204) = q := by omega
    simpa only [he] using case028_finite4_51 ⟨q-204,by omega⟩
  by_cases h52 : q < 212
  · have he : 208+(q-208) = q := by omega
    simpa only [he] using case028_finite4_52 ⟨q-208,by omega⟩
  by_cases h53 : q < 216
  · have he : 212+(q-212) = q := by omega
    simpa only [he] using case028_finite4_53 ⟨q-212,by omega⟩
  by_cases h54 : q < 220
  · have he : 216+(q-216) = q := by omega
    simpa only [he] using case028_finite4_54 ⟨q-216,by omega⟩
  by_cases h55 : q < 224
  · have he : 220+(q-220) = q := by omega
    simpa only [he] using case028_finite4_55 ⟨q-220,by omega⟩
  by_cases h56 : q < 228
  · have he : 224+(q-224) = q := by omega
    simpa only [he] using case028_finite4_56 ⟨q-224,by omega⟩
  by_cases h57 : q < 232
  · have he : 228+(q-228) = q := by omega
    simpa only [he] using case028_finite4_57 ⟨q-228,by omega⟩
  by_cases h58 : q < 236
  · have he : 232+(q-232) = q := by omega
    simpa only [he] using case028_finite4_58 ⟨q-232,by omega⟩
  by_cases h59 : q < 240
  · have he : 236+(q-236) = q := by omega
    simpa only [he] using case028_finite4_59 ⟨q-236,by omega⟩
  by_cases h60 : q < 244
  · have he : 240+(q-240) = q := by omega
    simpa only [he] using case028_finite4_60 ⟨q-240,by omega⟩
  by_cases h61 : q < 248
  · have he : 244+(q-244) = q := by omega
    simpa only [he] using case028_finite4_61 ⟨q-244,by omega⟩
  by_cases h62 : q < 252
  · have he : 248+(q-248) = q := by omega
    simpa only [he] using case028_finite4_62 ⟨q-248,by omega⟩
  by_cases h63 : q < 256
  · have he : 252+(q-252) = q := by omega
    simpa only [he] using case028_finite4_63 ⟨q-252,by omega⟩
  by_cases h64 : q < 260
  · have he : 256+(q-256) = q := by omega
    simpa only [he] using case028_finite4_64 ⟨q-256,by omega⟩
  by_cases h65 : q < 264
  · have he : 260+(q-260) = q := by omega
    simpa only [he] using case028_finite4_65 ⟨q-260,by omega⟩
  by_cases h66 : q < 268
  · have he : 264+(q-264) = q := by omega
    simpa only [he] using case028_finite4_66 ⟨q-264,by omega⟩
  by_cases h67 : q < 272
  · have he : 268+(q-268) = q := by omega
    simpa only [he] using case028_finite4_67 ⟨q-268,by omega⟩
  by_cases h68 : q < 276
  · have he : 272+(q-272) = q := by omega
    simpa only [he] using case028_finite4_68 ⟨q-272,by omega⟩
  by_cases h69 : q < 280
  · have he : 276+(q-276) = q := by omega
    simpa only [he] using case028_finite4_69 ⟨q-276,by omega⟩
  by_cases h70 : q < 284
  · have he : 280+(q-280) = q := by omega
    simpa only [he] using case028_finite4_70 ⟨q-280,by omega⟩
  by_cases h71 : q < 288
  · have he : 284+(q-284) = q := by omega
    simpa only [he] using case028_finite4_71 ⟨q-284,by omega⟩
  by_cases h72 : q < 292
  · have he : 288+(q-288) = q := by omega
    simpa only [he] using case028_finite4_72 ⟨q-288,by omega⟩
  by_cases h73 : q < 296
  · have he : 292+(q-292) = q := by omega
    simpa only [he] using case028_finite4_73 ⟨q-292,by omega⟩
  by_cases h74 : q < 300
  · have he : 296+(q-296) = q := by omega
    simpa only [he] using case028_finite4_74 ⟨q-296,by omega⟩
  by_cases h75 : q < 304
  · have he : 300+(q-300) = q := by omega
    simpa only [he] using case028_finite4_75 ⟨q-300,by omega⟩
  by_cases h76 : q < 308
  · have he : 304+(q-304) = q := by omega
    simpa only [he] using case028_finite4_76 ⟨q-304,by omega⟩
  by_cases h77 : q < 312
  · have he : 308+(q-308) = q := by omega
    simpa only [he] using case028_finite4_77 ⟨q-308,by omega⟩
  by_cases h78 : q < 316
  · have he : 312+(q-312) = q := by omega
    simpa only [he] using case028_finite4_78 ⟨q-312,by omega⟩
  by_cases h79 : q < 320
  · have he : 316+(q-316) = q := by omega
    simpa only [he] using case028_finite4_79 ⟨q-316,by omega⟩
  by_cases h80 : q < 324
  · have he : 320+(q-320) = q := by omega
    simpa only [he] using case028_finite4_80 ⟨q-320,by omega⟩
  by_cases h81 : q < 328
  · have he : 324+(q-324) = q := by omega
    simpa only [he] using case028_finite4_81 ⟨q-324,by omega⟩
  by_cases h82 : q < 332
  · have he : 328+(q-328) = q := by omega
    simpa only [he] using case028_finite4_82 ⟨q-328,by omega⟩
  by_cases h83 : q < 336
  · have he : 332+(q-332) = q := by omega
    simpa only [he] using case028_finite4_83 ⟨q-332,by omega⟩
  by_cases h84 : q < 340
  · have he : 336+(q-336) = q := by omega
    simpa only [he] using case028_finite4_84 ⟨q-336,by omega⟩
  by_cases h85 : q < 344
  · have he : 340+(q-340) = q := by omega
    simpa only [he] using case028_finite4_85 ⟨q-340,by omega⟩
  by_cases h86 : q < 348
  · have he : 344+(q-344) = q := by omega
    simpa only [he] using case028_finite4_86 ⟨q-344,by omega⟩
  by_cases h87 : q < 352
  · have he : 348+(q-348) = q := by omega
    simpa only [he] using case028_finite4_87 ⟨q-348,by omega⟩
  by_cases h88 : q < 356
  · have he : 352+(q-352) = q := by omega
    simpa only [he] using case028_finite4_88 ⟨q-352,by omega⟩
  by_cases h89 : q < 360
  · have he : 356+(q-356) = q := by omega
    simpa only [he] using case028_finite4_89 ⟨q-356,by omega⟩
  by_cases h90 : q < 364
  · have he : 360+(q-360) = q := by omega
    simpa only [he] using case028_finite4_90 ⟨q-360,by omega⟩
  by_cases h91 : q < 368
  · have he : 364+(q-364) = q := by omega
    simpa only [he] using case028_finite4_91 ⟨q-364,by omega⟩
  by_cases h92 : q < 372
  · have he : 368+(q-368) = q := by omega
    simpa only [he] using case028_finite4_92 ⟨q-368,by omega⟩
  by_cases h93 : q < 376
  · have he : 372+(q-372) = q := by omega
    simpa only [he] using case028_finite4_93 ⟨q-372,by omega⟩
  by_cases h94 : q < 380
  · have he : 376+(q-376) = q := by omega
    simpa only [he] using case028_finite4_94 ⟨q-376,by omega⟩
  by_cases h95 : q < 384
  · have he : 380+(q-380) = q := by omega
    simpa only [he] using case028_finite4_95 ⟨q-380,by omega⟩
  by_cases h96 : q < 388
  · have he : 384+(q-384) = q := by omega
    simpa only [he] using case028_finite4_96 ⟨q-384,by omega⟩
  by_cases h97 : q < 392
  · have he : 388+(q-388) = q := by omega
    simpa only [he] using case028_finite4_97 ⟨q-388,by omega⟩
  by_cases h98 : q < 396
  · have he : 392+(q-392) = q := by omega
    simpa only [he] using case028_finite4_98 ⟨q-392,by omega⟩
  by_cases h99 : q < 400
  · have he : 396+(q-396) = q := by omega
    simpa only [he] using case028_finite4_99 ⟨q-396,by omega⟩
  by_cases h100 : q < 404
  · have he : 400+(q-400) = q := by omega
    simpa only [he] using case028_finite4_100 ⟨q-400,by omega⟩
  by_cases h101 : q < 408
  · have he : 404+(q-404) = q := by omega
    simpa only [he] using case028_finite4_101 ⟨q-404,by omega⟩
  by_cases h102 : q < 412
  · have he : 408+(q-408) = q := by omega
    simpa only [he] using case028_finite4_102 ⟨q-408,by omega⟩
  by_cases h103 : q < 416
  · have he : 412+(q-412) = q := by omega
    simpa only [he] using case028_finite4_103 ⟨q-412,by omega⟩
  by_cases h104 : q < 420
  · have he : 416+(q-416) = q := by omega
    simpa only [he] using case028_finite4_104 ⟨q-416,by omega⟩
  by_cases h105 : q < 424
  · have he : 420+(q-420) = q := by omega
    simpa only [he] using case028_finite4_105 ⟨q-420,by omega⟩
  by_cases h106 : q < 428
  · have he : 424+(q-424) = q := by omega
    simpa only [he] using case028_finite4_106 ⟨q-424,by omega⟩
  by_cases h107 : q < 432
  · have he : 428+(q-428) = q := by omega
    simpa only [he] using case028_finite4_107 ⟨q-428,by omega⟩
  by_cases h108 : q < 436
  · have he : 432+(q-432) = q := by omega
    simpa only [he] using case028_finite4_108 ⟨q-432,by omega⟩
  by_cases h109 : q < 440
  · have he : 436+(q-436) = q := by omega
    simpa only [he] using case028_finite4_109 ⟨q-436,by omega⟩
  by_cases h110 : q < 444
  · have he : 440+(q-440) = q := by omega
    simpa only [he] using case028_finite4_110 ⟨q-440,by omega⟩
  by_cases h111 : q < 448
  · have he : 444+(q-444) = q := by omega
    simpa only [he] using case028_finite4_111 ⟨q-444,by omega⟩
  by_cases h112 : q < 452
  · have he : 448+(q-448) = q := by omega
    simpa only [he] using case028_finite4_112 ⟨q-448,by omega⟩
  by_cases h113 : q < 456
  · have he : 452+(q-452) = q := by omega
    simpa only [he] using case028_finite4_113 ⟨q-452,by omega⟩
  by_cases h114 : q < 460
  · have he : 456+(q-456) = q := by omega
    simpa only [he] using case028_finite4_114 ⟨q-456,by omega⟩
  by_cases h115 : q < 464
  · have he : 460+(q-460) = q := by omega
    simpa only [he] using case028_finite4_115 ⟨q-460,by omega⟩
  by_cases h116 : q < 468
  · have he : 464+(q-464) = q := by omega
    simpa only [he] using case028_finite4_116 ⟨q-464,by omega⟩
  by_cases h117 : q < 472
  · have he : 468+(q-468) = q := by omega
    simpa only [he] using case028_finite4_117 ⟨q-468,by omega⟩
  by_cases h118 : q < 476
  · have he : 472+(q-472) = q := by omega
    simpa only [he] using case028_finite4_118 ⟨q-472,by omega⟩
  by_cases h119 : q < 480
  · have he : 476+(q-476) = q := by omega
    simpa only [he] using case028_finite4_119 ⟨q-476,by omega⟩
  by_cases h120 : q < 484
  · have he : 480+(q-480) = q := by omega
    simpa only [he] using case028_finite4_120 ⟨q-480,by omega⟩
  by_cases h121 : q < 488
  · have he : 484+(q-484) = q := by omega
    simpa only [he] using case028_finite4_121 ⟨q-484,by omega⟩
  by_cases h122 : q < 492
  · have he : 488+(q-488) = q := by omega
    simpa only [he] using case028_finite4_122 ⟨q-488,by omega⟩
  by_cases h123 : q < 496
  · have he : 492+(q-492) = q := by omega
    simpa only [he] using case028_finite4_123 ⟨q-492,by omega⟩
  by_cases h124 : q < 500
  · have he : 496+(q-496) = q := by omega
    simpa only [he] using case028_finite4_124 ⟨q-496,by omega⟩
  by_cases h125 : q < 504
  · have he : 500+(q-500) = q := by omega
    simpa only [he] using case028_finite4_125 ⟨q-500,by omega⟩
  by_cases h126 : q < 508
  · have he : 504+(q-504) = q := by omega
    simpa only [he] using case028_finite4_126 ⟨q-504,by omega⟩
  by_cases h127 : q < 512
  · have he : 508+(q-508) = q := by omega
    simpa only [he] using case028_finite4_127 ⟨q-508,by omega⟩
  by_cases h128 : q < 516
  · have he : 512+(q-512) = q := by omega
    simpa only [he] using case028_finite4_128 ⟨q-512,by omega⟩
  by_cases h129 : q < 520
  · have he : 516+(q-516) = q := by omega
    simpa only [he] using case028_finite4_129 ⟨q-516,by omega⟩
  by_cases h130 : q < 524
  · have he : 520+(q-520) = q := by omega
    simpa only [he] using case028_finite4_130 ⟨q-520,by omega⟩
  by_cases h131 : q < 528
  · have he : 524+(q-524) = q := by omega
    simpa only [he] using case028_finite4_131 ⟨q-524,by omega⟩
  by_cases h132 : q < 532
  · have he : 528+(q-528) = q := by omega
    simpa only [he] using case028_finite4_132 ⟨q-528,by omega⟩
  by_cases h133 : q < 536
  · have he : 532+(q-532) = q := by omega
    simpa only [he] using case028_finite4_133 ⟨q-532,by omega⟩
  by_cases h134 : q < 540
  · have he : 536+(q-536) = q := by omega
    simpa only [he] using case028_finite4_134 ⟨q-536,by omega⟩
  by_cases h135 : q < 544
  · have he : 540+(q-540) = q := by omega
    simpa only [he] using case028_finite4_135 ⟨q-540,by omega⟩
  by_cases h136 : q < 548
  · have he : 544+(q-544) = q := by omega
    simpa only [he] using case028_finite4_136 ⟨q-544,by omega⟩
  by_cases h137 : q < 552
  · have he : 548+(q-548) = q := by omega
    simpa only [he] using case028_finite4_137 ⟨q-548,by omega⟩
  by_cases h138 : q < 556
  · have he : 552+(q-552) = q := by omega
    simpa only [he] using case028_finite4_138 ⟨q-552,by omega⟩
  by_cases h139 : q < 560
  · have he : 556+(q-556) = q := by omega
    simpa only [he] using case028_finite4_139 ⟨q-556,by omega⟩
  by_cases h140 : q < 564
  · have he : 560+(q-560) = q := by omega
    simpa only [he] using case028_finite4_140 ⟨q-560,by omega⟩
  by_cases h141 : q < 568
  · have he : 564+(q-564) = q := by omega
    simpa only [he] using case028_finite4_141 ⟨q-564,by omega⟩
  by_cases h142 : q < 572
  · have he : 568+(q-568) = q := by omega
    simpa only [he] using case028_finite4_142 ⟨q-568,by omega⟩
  by_cases h143 : q < 576
  · have he : 572+(q-572) = q := by omega
    simpa only [he] using case028_finite4_143 ⟨q-572,by omega⟩
  by_cases h144 : q < 580
  · have he : 576+(q-576) = q := by omega
    simpa only [he] using case028_finite4_144 ⟨q-576,by omega⟩
  by_cases h145 : q < 584
  · have he : 580+(q-580) = q := by omega
    simpa only [he] using case028_finite4_145 ⟨q-580,by omega⟩
  by_cases h146 : q < 588
  · have he : 584+(q-584) = q := by omega
    simpa only [he] using case028_finite4_146 ⟨q-584,by omega⟩
  by_cases h147 : q < 592
  · have he : 588+(q-588) = q := by omega
    simpa only [he] using case028_finite4_147 ⟨q-588,by omega⟩
  by_cases h148 : q < 596
  · have he : 592+(q-592) = q := by omega
    simpa only [he] using case028_finite4_148 ⟨q-592,by omega⟩
  have he : 596+(q-596) = q := by omega
  simpa only [he] using case028_finite4_149 ⟨q-596,by omega⟩

private theorem finite_row_size : certificate028.rows.size = 542 := by
  rw [evaluation_rows]
  rfl
private theorem finite_pool_size : certificate028.pool.size = 600 := by
  rw [evaluation_pool]
  rfl
private theorem rows_check : certificate028.rows.toList.all (rowB certificate028) = true := by
  apply List.all_eq_true.mpr
  intro row hrow
  obtain ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hrow)
  have hj' : j < 542 := by simpa only [finite_row_size] using hj
  have h := (Bool.and_eq_true_iff.mp (finite_checks j (by omega))).1
  rw [if_pos hj, getElem!_pos certificate028.rows j hj, he] at h
  exact h
private theorem covers_check : (List.range certificate028.pool.size).all (localCoverB certificate028) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hj'' : j < 600 := by simpa only [finite_pool_size] using hj'
  have h := (Bool.and_eq_true_iff.mp (finite_checks j (by omega))).2
  simpa only [if_pos hj'] using h

private theorem evaluated_cost : cost certificate028 = 192667005 := by
  rw [cost_fold, evaluation_rows]
  rfl
private theorem evaluated_deleted : deletedCount certificate028 = 192 := by
  decide_cbv
private theorem cost_check : decide (cost certificate028 < certificate028.denominator * (deletedCount certificate028+1)) = true := by
  rw [evaluated_cost, evaluated_deleted, evaluation_denominator]
  decide_cbv
theorem solution : CompletionBound (decode 99) (0 : ZMod 3) := by
  have hs : certificate028.blockers.size = 6561 := by
    simp only [certificate028, binaryBlockers, Array.size_ofFn]
  have hb : CompletionBound (decode certificate028.normal) certificate028.level := by
    apply boolean_check_completion_bound
    unfold verifyB
    rw [hs, all_blocks, rows_check, covers_check, cost_check]
    decide_cbv
  exact hb
#print axioms solution
