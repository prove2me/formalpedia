-- Prove2me | solution 1 for N4Code.linear_c0form_not_optimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:40:04.219767+00:00
-- url     : https://prove2.me/submissions/185e10b8-a11b-4013-8931-4a2c2b93dd0a

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_e0.hex_58.Thm_N4Code_linCode_ne_equiv_c0form_r2
import Theorems.hex_5b.hex_93.Thm_N4Code_linCode_ne_equiv_c0form_r1a
import Theorems.hex_d2.hex_00.Thm_N4Code_linCode_ne_equiv_c0form_r1b
import Theorems.hex_71.hex_11.Thm_N4Code_linCode_ne_equiv_c0form_r0a
import Theorems.hex_90.hex_d5.Thm_N4Code_linCode_ne_equiv_c0form_r0b
import Theorems.hex_4c.hex_8c.Thm_N4Code_n_eq_3k_sub1
import Theorems.hex_d7.hex_92.Thm_N4Code_n_eq_3k
import Theorems.hex_88.hex_eb.Thm_N4Code_n_eq_3k_add1
import Theorems.hex_be.hex_9e.Thm_N4Code_n_plus1_div3_of_mod2
import Theorems.hex_c6.hex_5a.Thm_N4Code_n_minus1_div3_of_mod1
import Theorems.hex_8c.hex_a6.Thm_N4Code_cast_linCode
import Theorems.hex_d0.hex_66.Thm_N4Code_isLinear_linCode_of_two_pos
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_0b.hex_5e.Thm_N4Code_isLinear_linCode
import Theorems.hex_07.hex_49.Thm_N4Code_linear_opt_residue0
import Theorems.hex_1e.hex_7e.Thm_N4Code_linear_opt_residue1
import Theorems.hex_e3.hex_2e.Thm_N4Code_linear_opt_residue2
import Theorems.hex_fd.hex_3a.Thm_N4Code_universalStrictBetter_of_cast


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (hn : 3 < n) (hodd : Odd n) {b c : ℕ}
    (hsum : 1 + b + c = n) (hb : Odd b) (hc : Odd c) :
    ∃ O : Code n, IsLinear O ∧ UniversalStrictBetter O (linCode 1 b c hsum) := by
  have hpos : (0 < 1 ∧ 0 < b) ∨ (0 < 1 ∧ 0 < c) ∨ (0 < b ∧ 0 < c) :=
    Or.inl ⟨by norm_num, by rcases hb with ⟨m, hm⟩; omega⟩
  have hlin : IsLinear (linCode 1 b c hsum) := isLinear_linCode_of_two_pos hsum hpos
  by_cases h2 : n % 3 = 2
  · have hsumk : (n + 1) / 3 + (n + 1) / 3 + ((n + 1) / 3 - 1) = n := (n_eq_3k_sub1 h2).symm
    have hsum' : 1 + b + c = (n + 1) / 3 + (n + 1) / 3 + ((n + 1) / 3 - 1) := by omega
    have hlin' : IsLinear (linCode 1 b c hsum') := isLinear_linCode_of_two_pos hsum' hpos
    have hk1 : 1 ≤ (n + 1) / 3 := by
      rw [n_plus1_div3_of_mod2 h2]
      have hn3 : 3 * (n / 3) + 2 = n := by rw [← Nat.mod_add_div n 3]; omega
      have hq : 1 ≤ n / 3 := by omega
      omega
    have hk2 : 2 ≤ (n + 1) / 3 := by
      rw [n_plus1_div3_of_mod2 h2]
      have hn3 : 3 * (n / 3) + 2 = n := by rw [← Nat.mod_add_div n 3]; omega
      have hq : 1 ≤ n / 3 := by omega
      omega
    have hne : ¬ Equivalent (linCode ((n + 1) / 3) ((n + 1) / 3) (((n + 1) / 3) - 1) rfl)
        (linCode 1 b c hsum') := by
      intro h
      exact (linCode_ne_equiv_c0form_r2 hsum' rfl hb hc hk2) (equivalent_symm h)
    have hdom' : UniversalStrictBetter (linCode ((n + 1) / 3) ((n + 1) / 3) (((n + 1) / 3) - 1) rfl)
        (linCode 1 b c hsum') :=
      linear_opt_residue2 (hk := hk1) (D := linCode 1 b c hsum') hlin' hne
    have hdom : UniversalStrictBetter
        (cast (congrArg Code hsumk) (linCode ((n + 1) / 3) ((n + 1) / 3) (((n + 1) / 3) - 1) rfl))
        (cast (congrArg Code hsumk) (linCode 1 b c hsum')) :=
      universalStrictBetter_of_cast hsumk hdom'
    exact ⟨linCode ((n + 1) / 3) ((n + 1) / 3) (((n + 1) / 3) - 1) hsumk,
      isLinear_linCode (a := (n + 1) / 3) (b := (n + 1) / 3) (c := ((n + 1) / 3) - 1)
        (by omega) (by omega) hsumk,
      by simpa [linCode] using hdom⟩
  · by_cases h0 : n % 3 = 0
    · have hk3 : 3 ≤ n / 3 := by
        rcases hodd with ⟨m, hm⟩
        by_contra hnot
        have hn3 : 3 * (n / 3) = n := by rw [← Nat.mod_add_div n 3]; omega
        omega
      have hsumk : n / 3 + 1 + n / 3 + (n / 3 - 1) = n := (n_eq_3k h0 (by omega)).symm
      have hsum' : 1 + b + c = n / 3 + 1 + n / 3 + (n / 3 - 1) := by omega
      have hlin' : IsLinear (linCode 1 b c hsum') := isLinear_linCode_of_two_pos hsum' hpos
      have hsumI1 : (n / 3 + 1) + (n / 3 + 1) + (n / 3 - 2) = n / 3 + 1 + n / 3 + (n / 3 - 1) := by omega
      have hsumI2 : (n / 3 + 1) + n / 3 + (n / 3 - 1) = n / 3 + 1 + n / 3 + (n / 3 - 1) := rfl
      have hne1 : ¬ Equivalent (linCode (n / 3 + 1) (n / 3 + 1) (n / 3 - 2) hsumI1)
          (linCode 1 b c hsum') := by
        intro h
        exact (linCode_ne_equiv_c0form_r0a hsum' hsumI1 hb hc hk3) (equivalent_symm h)
      have hne2 : ¬ Equivalent (linCode (n / 3 + 1) (n / 3) (n / 3 - 1) hsumI2)
          (linCode 1 b c hsum') := by
        intro h
        exact (linCode_ne_equiv_c0form_r0b hsum' hsumI2 hb hc hk3) (equivalent_symm h)
      have hres0' := (linear_opt_residue0 (hk := (by omega : 2 ≤ n / 3))).1
      have hres0 := hres0' (D := linCode 1 b c hsum') hlin' hne1 hne2
      have hdom : UniversalStrictBetter (linCode (n / 3 + 1) (n / 3 + 1) (n / 3 - 2) hsumI1)
          (linCode 1 b c hsum') := hres0
      have hdomn : UniversalStrictBetter
          (cast (congrArg Code hsumk) (linCode (n / 3 + 1) (n / 3 + 1) (n / 3 - 2) hsumI1))
          (cast (congrArg Code hsumk) (linCode 1 b c hsum')) :=
        universalStrictBetter_of_cast hsumk hdom
      exact ⟨linCode (n / 3 + 1) (n / 3 + 1) (n / 3 - 2) (by omega : (n / 3 + 1) + (n / 3 + 1) + (n / 3 - 2) = n),
        isLinear_linCode (a := n / 3 + 1) (b := n / 3 + 1) (c := n / 3 - 2)
          (by omega) (by omega) (by omega : (n / 3 + 1) + (n / 3 + 1) + (n / 3 - 2) = n), by
          rw [cast_linCode hsumk hsumI1 (by omega : (n / 3 + 1) + (n / 3 + 1) + (n / 3 - 2) = n),
            cast_linCode hsumk hsum' hsum] at hdomn
          exact hdomn⟩
    · have hk2 : 2 ≤ (n - 1) / 3 := by
        rw [n_minus1_div3_of_mod1 (by omega : n % 3 = 1) (by omega : 1 ≤ n)]
        have hn3 : 3 * (n / 3) + 1 = n := by rw [← Nat.mod_add_div n 3]; omega
        rcases hodd with ⟨m, hm⟩
        by_contra hnot
        omega
      have hsumk : (n - 1) / 3 + 1 + (n - 1) / 3 + (n - 1) / 3 = n := (n_eq_3k_add1 (by omega : n % 3 = 1) (by omega : 1 ≤ n)).symm
      have hsum' : 1 + b + c = (n - 1) / 3 + 1 + (n - 1) / 3 + (n - 1) / 3 := by omega
      have hlin' : IsLinear (linCode 1 b c hsum') := isLinear_linCode_of_two_pos hsum' hpos
      have hsumI1 : ((n - 1) / 3 + 1) + (n - 1) / 3 + (n - 1) / 3 = (n - 1) / 3 + 1 + (n - 1) / 3 + (n - 1) / 3 := rfl
      have hsumI2 : ((n - 1) / 3 + 2) + (n - 1) / 3 + ((n - 1) / 3 - 1) = (n - 1) / 3 + 1 + (n - 1) / 3 + (n - 1) / 3 := by omega
      have hne1 : ¬ Equivalent (linCode ((n - 1) / 3 + 1) ((n - 1) / 3) ((n - 1) / 3) hsumI1)
          (linCode 1 b c hsum') := by
        intro h
        exact (linCode_ne_equiv_c0form_r1a hsum' hsumI1 hb hc hk2) (equivalent_symm h)
      have hne2 : ¬ Equivalent (linCode ((n - 1) / 3 + 2) ((n - 1) / 3) ((n - 1) / 3 - 1) hsumI2)
          (linCode 1 b c hsum') := by
        intro h
        exact (linCode_ne_equiv_c0form_r1b hsum' hsumI2 hb hc hk2) (equivalent_symm h)
      have hres1' := (linear_opt_residue1 (hk := (by omega : 1 ≤ (n - 1) / 3))).1
      have hres1 := hres1' (D := linCode 1 b c hsum') hlin' hne1 hne2
      have hdom : UniversalStrictBetter (linCode ((n - 1) / 3 + 1) ((n - 1) / 3) ((n - 1) / 3) hsumI1)
          (linCode 1 b c hsum') := hres1
      have hdomn : UniversalStrictBetter
          (cast (congrArg Code hsumk) (linCode ((n - 1) / 3 + 1) ((n - 1) / 3) ((n - 1) / 3) hsumI1))
          (cast (congrArg Code hsumk) (linCode 1 b c hsum')) :=
        universalStrictBetter_of_cast hsumk hdom
      exact ⟨linCode ((n - 1) / 3 + 1) ((n - 1) / 3) ((n - 1) / 3) (by omega : ((n - 1) / 3 + 1) + (n - 1) / 3 + (n - 1) / 3 = n),
        isLinear_linCode (a := (n - 1) / 3 + 1) (b := (n - 1) / 3) (c := (n - 1) / 3)
          (by omega) (by omega) (by omega : ((n - 1) / 3 + 1) + (n - 1) / 3 + (n - 1) / 3 = n), by
          rw [cast_linCode hsumk hsumI1 (by omega : ((n - 1) / 3 + 1) + (n - 1) / 3 + (n - 1) / 3 = n),
            cast_linCode hsumk hsum' hsum] at hdomn
          exact hdomn⟩
end N4Code
