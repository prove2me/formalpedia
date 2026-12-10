-- Prove2me | solution 2 for QAlgorithms.GottesmanIntro.quantumGV_exists
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T18:16:50.269975+00:00
-- url     : https://prove2.me/submissions/18935985-6f8e-4be7-a292-48dfe5f9e61b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_93.hex_08.Def_QAlgorithms_Defs_FTCircuit
import Theorems.hex_f7.hex_ff.Thm_QAlgorithms_GottesmanIntro_gv1592_isotropic_witness_v2
import Theorems.hex_66.hex_44.Thm_QAlgorithms_GottesmanIntro_gv1592_code_of_isotropic_v2
set_option autoImplicit false
open QAlgorithms QAlgorithms.Stabilizer
open scoped Matrix

theorem solution :
    ∀ n k d : ℕ, 1 ≤ d →
      (∑ j ∈ Finset.range d, 3 ^ j * n.choose j) * 2 ^ k ≤ 2 ^ n →
      ∃ C : Submodule ℂ (EuclideanSpace ℂ (Qubits n)), IsQCode n k d C := by
  intro n k d hd h
  obtain ⟨S, hiso, hfin, hwt⟩ := QAlgorithms.GottesmanIntro.gv1592_isotropic_witness_v2 n k d hd h
  have hV : 1 ≤ ∑ j ∈ Finset.range d, 3 ^ j * n.choose j := by
    have hmem : (0 : ℕ) ∈ Finset.range d := Finset.mem_range.mpr hd
    have h0 := Finset.single_le_sum (f := fun j => 3 ^ j * n.choose j) (fun i _ => Nat.zero_le _) hmem
    simp at h0 ⊢; omega
  have hle : 2 ^ k ≤ 2 ^ n := le_trans (Nat.le_mul_of_pos_left _ hV) h
  have hk : k ≤ n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  obtain ⟨C, hC, _⟩ := QAlgorithms.GottesmanIntro.gv1592_code_of_isotropic_v2 n k d S hiso hfin hk hwt
  exact ⟨C, hC⟩
