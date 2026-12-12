-- Prove2me | solution 1 for PermutohedronHallSharp.case_a_farkas_rigidity_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:31:19.003053+00:00
-- url     : https://prove2.me/submissions/39ad4980-a9f9-4375-9c5f-42274f22fece

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF
import Theorems.hex_ee.hex_8f.Thm_PermutohedronHallSharp_six_nonneg_weighted_zero

open PermutohedronHallSharp

theorem solution
    (lamNum lamDen k11 k12 k13 k22 k44 : Int)
    (hk44 : k44 ≥ 0)
    (h11 : 2 * k11 ≤ 2 * lamDen - 2 * lamNum)
    (h12 : 2 * k12 ≤ (2 * k11) + 2 * lamDen - 3 * lamNum)
    (h13 : 2 * k13 ≤ (6 * k12) + 2 * lamDen - 4 * lamNum)
    (h22 : 2 * k22 ≤ 2 * (2 * k11) + 2 * lamDen - 4 * lamNum)
    (h44 : 2 * k44 ≤ 2 * (8 * k13 + 6 * k22) + 2 * lamDen - 8 * lamNum)
    (heq : 104 * lamNum = 75 * lamDen) :
    k44 = 0 ∧
    104 * k11 = 29 * lamDen ∧
    208 * k12 = 41 * lamDen ∧
    208 * k13 = 31 * lamDen ∧
    208 * k22 = 24 * lamDen ∧
    208 * (2 * k11) = 116 * lamDen ∧
    208 * (6 * k12) = 246 * lamDen ∧
    208 * (8 * k13 + 6 * k22) = 392 * lamDen := by
  have hsum :
      36 * (2 * lamDen - 2 * lamNum - 2 * k11) +
      24 * (2 * k11 + 2 * lamDen - 3 * lamNum - 2 * k12) +
      8 * (6 * k12 + 2 * lamDen - 4 * lamNum - 2 * k13) +
      6 * (4 * k11 + 2 * lamDen - 4 * lamNum - 2 * k22) +
      (16 * k13 + 12 * k22 + 2 * lamDen - 8 * lamNum - 2 * k44) +
      2 * k44 = 0 := by
    clear h11 h12 h13 h22 h44 hk44
    omega
  have ⟨hz11, hz12, hz13, hz22, _, hz44⟩ :=
    six_nonneg_weighted_zero
      (2 * lamDen - 2 * lamNum - 2 * k11)
      (2 * k11 + 2 * lamDen - 3 * lamNum - 2 * k12)
      (6 * k12 + 2 * lamDen - 4 * lamNum - 2 * k13)
      (4 * k11 + 2 * lamDen - 4 * lamNum - 2 * k22)
      (16 * k13 + 12 * k22 + 2 * lamDen - 8 * lamNum - 2 * k44)
      k44
      (by clear h12 h13 h22 h44 heq hk44 hsum; omega)
      (by clear h11 h13 h22 h44 heq hk44 hsum; omega)
      (by clear h11 h12 h22 h44 heq hk44 hsum; omega)
      (by clear h11 h12 h13 h44 heq hk44 hsum; omega)
      (by clear h11 h12 h13 h22 heq hk44 hsum; omega)
      hk44
      hsum
  clear h11 h12 h13 h22 h44 hsum hk44
  have hk11 : 104 * k11 = 29 * lamDen := by clear hz12 hz13 hz22 hz44; omega
  have hk12 : 208 * k12 = 41 * lamDen := by clear hz11 hz13 hz22 hz44; omega
  have hk13 : 208 * k13 = 31 * lamDen := by clear hz11 hz12 hz22 hz44 hk11; omega
  have hk22 : 208 * k22 = 24 * lamDen := by clear hz11 hz12 hz13 hz44 hk12 hk13; omega
  clear hz11 hz12 hz13 hz22 heq
  refine ⟨hz44, hk11, hk12, hk13, hk22, ?_, ?_, ?_⟩
  · clear hk12 hk13 hk22 hz44; omega
  · clear hk11 hk13 hk22 hz44; omega
  · clear hk11 hk12 hz44; omega
