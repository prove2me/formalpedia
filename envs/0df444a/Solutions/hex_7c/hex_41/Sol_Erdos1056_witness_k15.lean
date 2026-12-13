-- Prove2me | solution 1 for Erdos1056.witness_k15
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:18:42.265579+00:00
-- url     : https://prove2.me/submissions/78f1966c-be50-44bb-a153-40e53231f347

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_f0.hex_d8.Thm_Erdos1056_chunk_01
import Theorems.hex_1b.hex_6e.Thm_Erdos1056_chunk_02
import Theorems.hex_06.hex_89.Thm_Erdos1056_chunk_03
import Theorems.hex_a0.hex_db.Thm_Erdos1056_chunk_04
import Theorems.hex_6f.hex_ab.Thm_Erdos1056_chunk_05
import Theorems.hex_2b.hex_c9.Thm_Erdos1056_chunk_06
import Theorems.hex_d1.hex_e8.Thm_Erdos1056_chunk_07
import Theorems.hex_9d.hex_3b.Thm_Erdos1056_chunk_08
import Theorems.hex_37.hex_ab.Thm_Erdos1056_chunk_09
import Theorems.hex_83.hex_c9.Thm_Erdos1056_chunk_10
import Theorems.hex_2c.hex_22.Thm_Erdos1056_chunk_11
import Theorems.hex_fc.hex_f5.Thm_Erdos1056_chunk_12
import Theorems.hex_0d.hex_46.Thm_Erdos1056_chunk_13
import Theorems.hex_9f.hex_1c.Thm_Erdos1056_chunk_14
import Theorems.hex_86.hex_7c.Thm_Erdos1056_chunk_15
import Theorems.hex_5c.hex_1f.Thm_Erdos1056_chunk_16
import Theorems.hex_f5.hex_45.Thm_Erdos1056_chunk_17
import Theorems.hex_8e.hex_aa.Thm_Erdos1056_chunk_18
import Theorems.hex_8a.hex_ba.Thm_Erdos1056_chunk_19
import Theorems.hex_ef.hex_81.Thm_Erdos1056_chunk_20
import Theorems.hex_0b.hex_fb.Thm_Erdos1056_chunk_21
import Theorems.hex_0a.hex_de.Thm_Erdos1056_chunk_22
import Theorems.hex_00.hex_68.Thm_Erdos1056_chunk_23
import Theorems.hex_d1.hex_90.Thm_Erdos1056_chunk_24
import Theorems.hex_75.hex_e5.Thm_Erdos1056_chunk_25
import Theorems.hex_45.hex_2f.Thm_Erdos1056_chunk_26
import Theorems.hex_b6.hex_2a.Thm_Erdos1056_chunk_27
import Theorems.hex_e5.hex_88.Thm_Erdos1056_chunk_28
import Theorems.hex_94.hex_a8.Thm_Erdos1056_chunk_29
import Theorems.hex_19.hex_a8.Thm_Erdos1056_chunk_30
import Theorems.hex_99.hex_8a.Thm_Erdos1056_chunk_31
import Theorems.hex_6b.hex_cc.Thm_Erdos1056_chunk_32
import Theorems.hex_28.hex_0a.Thm_Erdos1056_chunk_33
import Theorems.hex_cc.hex_88.Thm_Erdos1056_chunk_34
import Theorems.hex_bd.hex_4c.Thm_Erdos1056_chunk_35
import Theorems.hex_dd.hex_6b.Thm_Erdos1056_chunk_36
import Theorems.hex_62.hex_8b.Thm_Erdos1056_chunk_37
import Theorems.hex_8c.hex_b0.Thm_Erdos1056_chunk_38
import Theorems.hex_59.hex_1a.Thm_Erdos1056_chunk_39
import Theorems.hex_72.hex_20.Thm_Erdos1056_chunk_40
import Theorems.hex_a4.hex_0e.Thm_Erdos1056_chunk_41
import Theorems.hex_50.hex_93.Thm_Erdos1056_chunk_42

open Finset

theorem mod_split {p a b c r s : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (h1 : (∏ x ∈ Ico a b, x) % p = r)
    (h2 : (∏ x ∈ Ico b c, x) % p = s) : (∏ x ∈ Ico a c, x) % p = r * s % p := by
  rw [← prod_Ico_consecutive _ hab hbc, Nat.mul_mod, h1, h2]

theorem iv_0 : (∏ x ∈ Ico 45567 291445, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_01
  exact h.trans (by decide)

theorem iv_1 : (∏ x ∈ Ico 291445 1119645, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_02
  exact h.trans (by decide)

theorem iv_2 : (∏ x ∈ Ico 1119645 3439000, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  exact h.trans (by decide)

theorem iv_3 : (∏ x ∈ Ico 3439000 3614661, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_06
  exact h.trans (by decide)

theorem iv_4 : (∏ x ∈ Ico 3614661 4448850, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_07
  exact h.trans (by decide)

theorem iv_5 : (∏ x ∈ Ico 4448850 5767104, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  exact h.trans (by decide)

theorem iv_6 : (∏ x ∈ Ico 5767104 11242337, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  exact h.trans (by decide)

theorem iv_7 : (∏ x ∈ Ico 11242337 11684542, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_16
  exact h.trans (by decide)

theorem iv_8 : (∏ x ∈ Ico 11684542 12800792, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_17
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_18
  exact h.trans (by decide)

theorem iv_9 : (∏ x ∈ Ico 12800792 18784811, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_19
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_20
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_21
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_22
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_23
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_24
  exact h.trans (by decide)

theorem iv_10 : (∏ x ∈ Ico 18784811 19897412, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_25
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_26
  exact h.trans (by decide)

theorem iv_11 : (∏ x ∈ Ico 19897412 19969552, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_27
  exact h.trans (by decide)

theorem iv_12 : (∏ x ∈ Ico 19969552 23762669, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_28
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_29
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_30
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_31
  exact h.trans (by decide)

theorem iv_13 : (∏ x ∈ Ico 23762669 33505795, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_32
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_33
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_34
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_35
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_36
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_37
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_38
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_39
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_40
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_41
  exact h.trans (by decide)

theorem iv_14 : (∏ x ∈ Ico 33505795 34394462, x) ≡ 1 [MOD 34614961] := by
  have h := Erdos1056.chunk_42
  exact h.trans (by decide)

theorem solution : Erdos1056.AllModProdEqualsOne 34614961 ![45567, 291445, 1119645, 3439000, 3614661, 4448850, 5767104, 11242337, 11684542, 12800792, 18784811, 19897412, 19969552, 23762669, 33505795, 34394462] := by
  intro i
  fin_cases i
  · exact iv_0
  · exact iv_1
  · exact iv_2
  · exact iv_3
  · exact iv_4
  · exact iv_5
  · exact iv_6
  · exact iv_7
  · exact iv_8
  · exact iv_9
  · exact iv_10
  · exact iv_11
  · exact iv_12
  · exact iv_13
  · exact iv_14
