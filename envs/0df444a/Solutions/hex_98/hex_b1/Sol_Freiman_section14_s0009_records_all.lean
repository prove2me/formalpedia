-- Prove2me | solution 1 for Freiman.section14_s0009_records_all
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T22:45:02.234224+00:00
-- url     : https://prove2.me/submissions/f98701db-e5a4-411a-9b5a-55e670689cb0

import Theorems.hex_bb.hex_be.Thm_Freiman_section14_s0009_records_0000_0032
import Theorems.hex_4d.hex_cd.Thm_Freiman_section14_s0009_records_0032_0064
import Theorems.hex_10.hex_7f.Thm_Freiman_section14_s0009_records_0064_0096
import Theorems.hex_43.hex_b1.Thm_Freiman_section14_s0009_records_0096_0128
import Theorems.hex_15.hex_86.Thm_Freiman_section14_s0009_records_0128_0160
import Theorems.hex_39.hex_82.Thm_Freiman_section14_s0009_records_0160_0192
import Theorems.hex_08.hex_69.Thm_Freiman_section14_s0009_records_0192_0224
import Theorems.hex_49.hex_6f.Thm_Freiman_section14_s0009_records_0224_0256
import Theorems.hex_5d.hex_dc.Thm_Freiman_section14_s0009_records_0256_0288
import Theorems.hex_bb.hex_06.Thm_Freiman_section14_s0009_records_0288_0320
import Theorems.hex_4b.hex_29.Thm_Freiman_section14_s0009_records_0320_0352
import Theorems.hex_f4.hex_b1.Thm_Freiman_section14_s0009_records_0352_0384
import Theorems.hex_82.hex_3a.Thm_Freiman_section14_s0009_records_0384_0416
import Theorems.hex_87.hex_89.Thm_Freiman_section14_s0009_records_0416_0448
import Theorems.hex_fb.hex_40.Thm_Freiman_section14_s0009_records_0448_0480
import Theorems.hex_c3.hex_9a.Thm_Freiman_section14_s0009_records_0480_0512
import Theorems.hex_7e.hex_c1.Thm_Freiman_section14_s0009_records_0512_0544
import Theorems.hex_c6.hex_26.Thm_Freiman_section14_s0009_records_0544_0576
import Theorems.hex_4f.hex_2e.Thm_Freiman_section14_s0009_records_0576_0608
import Theorems.hex_77.hex_e7.Thm_Freiman_section14_s0009_records_0608_0640
import Theorems.hex_d4.hex_0c.Thm_Freiman_section14_s0009_records_0640_0672
import Theorems.hex_4b.hex_35.Thm_Freiman_section14_s0009_records_0672_0704
import Theorems.hex_3e.hex_a1.Thm_Freiman_section14_s0009_records_0704_0736
import Theorems.hex_dc.hex_30.Thm_Freiman_section14_s0009_records_0736_0768
import Theorems.hex_59.hex_da.Thm_Freiman_section14_s0009_records_0768_0800
import Theorems.hex_2f.hex_70.Thm_Freiman_section14_s0009_records_0800_0832
import Theorems.hex_0f.hex_bc.Thm_Freiman_section14_s0009_records_0832_0864
import Theorems.hex_21.hex_df.Thm_Freiman_section14_s0009_records_0864_0896
import Theorems.hex_e5.hex_67.Thm_Freiman_section14_s0009_records_0896_0928
import Theorems.hex_98.hex_ef.Thm_Freiman_section14_s0009_records_0928_0960
import Theorems.hex_2a.hex_30.Thm_Freiman_section14_s0009_records_0960_0992
import Theorems.hex_38.hex_12.Thm_Freiman_section14_s0009_records_0992_1024
import Theorems.hex_5e.hex_e0.Thm_Freiman_section14_s0009_records_1024_1056
import Theorems.hex_35.hex_df.Thm_Freiman_section14_s0009_records_1056_1088
import Theorems.hex_cf.hex_28.Thm_Freiman_section14_s0009_records_1088_1120
import Theorems.hex_80.hex_ab.Thm_Freiman_section14_s0009_records_1120_1152
import Theorems.hex_6a.hex_af.Thm_Freiman_section14_s0009_records_1152_1184
import Theorems.hex_ff.hex_10.Thm_Freiman_section14_s0009_records_1184_1216
import Theorems.hex_df.hex_1e.Thm_Freiman_section14_s0009_records_1216_1248
import Theorems.hex_23.hex_cd.Thm_Freiman_section14_s0009_records_1248_1280
import Theorems.hex_26.hex_ca.Thm_Freiman_section14_s0009_records_1280_1312
import Theorems.hex_04.hex_f4.Thm_Freiman_section14_s0009_records_1312_1344
import Theorems.hex_8a.hex_17.Thm_Freiman_section14_s0009_records_1344_1376
import Theorems.hex_9f.hex_04.Thm_Freiman_section14_s0009_records_1376_1408
import Theorems.hex_a5.hex_37.Thm_Freiman_section14_s0009_records_1408_1440
import Theorems.hex_a1.hex_b9.Thm_Freiman_section14_s0009_records_1440_1472
import Theorems.hex_17.hex_d4.Thm_Freiman_section14_s0009_records_1472_1504
import Theorems.hex_17.hex_45.Thm_Freiman_section14_s0009_records_1504_1536
import Theorems.hex_46.hex_7c.Thm_Freiman_section14_s0009_records_1536_1568
import Theorems.hex_71.hex_73.Thm_Freiman_section14_s0009_records_1568_1600
import Theorems.hex_65.hex_45.Thm_Freiman_section14_s0009_records_1600_1632
import Theorems.hex_17.hex_f0.Thm_Freiman_section14_s0009_records_1632_1664
import Theorems.hex_db.hex_b8.Thm_Freiman_section14_s0009_records_1664_1696
import Theorems.hex_2a.hex_19.Thm_Freiman_section14_s0009_records_1696_1728
import Theorems.hex_7f.hex_da.Thm_Freiman_section14_s0009_records_1728_1760
import Theorems.hex_41.hex_09.Thm_Freiman_section14_s0009_records_1760_1792
import Theorems.hex_e9.hex_7c.Thm_Freiman_section14_s0009_records_1792_1824
import Theorems.hex_c5.hex_13.Thm_Freiman_section14_s0009_records_1824_1856
import Theorems.hex_17.hex_48.Thm_Freiman_section14_s0009_records_1856_1888
import Theorems.hex_0e.hex_6c.Thm_Freiman_section14_s0009_records_1888_1920
import Theorems.hex_f1.hex_15.Thm_Freiman_section14_s0009_records_1920_1952
import Theorems.hex_5a.hex_01.Thm_Freiman_section14_s0009_records_1952_1984
import Theorems.hex_11.hex_53.Thm_Freiman_section14_s0009_records_1984_2016
import Theorems.hex_9d.hex_87.Thm_Freiman_section14_s0009_records_2016_2048
import Theorems.hex_7d.hex_e1.Thm_Freiman_section14_s0009_records_2048_2080
import Theorems.hex_08.hex_d9.Thm_Freiman_section14_s0009_records_2080_2112
import Theorems.hex_5c.hex_d5.Thm_Freiman_section14_s0009_records_2112_2144
import Theorems.hex_18.hex_b5.Thm_Freiman_section14_s0009_records_2144_2176
import Theorems.hex_b7.hex_ad.Thm_Freiman_section14_s0009_records_2176_2208
import Theorems.hex_fd.hex_0d.Thm_Freiman_section14_s0009_records_2208_2240
import Theorems.hex_ca.hex_bf.Thm_Freiman_section14_s0009_records_2240_2272
import Theorems.hex_d7.hex_55.Thm_Freiman_section14_s0009_records_2272_2304
import Theorems.hex_54.hex_6c.Thm_Freiman_section14_s0009_records_2304_2336
import Theorems.hex_05.hex_2e.Thm_Freiman_section14_s0009_records_2336_2368
import Theorems.hex_f7.hex_78.Thm_Freiman_section14_s0009_records_2368_2400
import Theorems.hex_43.hex_2a.Thm_Freiman_section14_s0009_records_2400_2432
import Theorems.hex_57.hex_98.Thm_Freiman_section14_s0009_records_2432_2464
import Theorems.hex_17.hex_91.Thm_Freiman_section14_s0009_records_2464_2496
import Theorems.hex_88.hex_aa.Thm_Freiman_section14_s0009_records_2496_2528
import Theorems.hex_d4.hex_5d.Thm_Freiman_section14_s0009_records_2528_2560
import Theorems.hex_44.hex_ca.Thm_Freiman_section14_s0009_records_2560_2592
import Theorems.hex_1b.hex_4e.Thm_Freiman_section14_s0009_records_2592_2624
import Theorems.hex_92.hex_10.Thm_Freiman_section14_s0009_records_2624_2656
import Theorems.hex_96.hex_f2.Thm_Freiman_section14_s0009_records_2656_2688
import Theorems.hex_6b.hex_2c.Thm_Freiman_section14_s0009_records_2688_2720
import Theorems.hex_7a.hex_d2.Thm_Freiman_section14_s0009_records_2720_2752
import Theorems.hex_56.hex_8a.Thm_Freiman_section14_s0009_records_2752_2784
import Theorems.hex_07.hex_21.Thm_Freiman_section14_s0009_records_2784_2816
import Theorems.hex_18.hex_01.Thm_Freiman_section14_s0009_records_2816_2848
import Theorems.hex_dc.hex_fb.Thm_Freiman_section14_s0009_records_2848_2880
import Theorems.hex_d1.hex_db.Thm_Freiman_section14_s0009_records_2880_2912
import Theorems.hex_d1.hex_d2.Thm_Freiman_section14_s0009_records_2912_2944
import Theorems.hex_d5.hex_4d.Thm_Freiman_section14_s0009_records_2944_2976
import Theorems.hex_09.hex_af.Thm_Freiman_section14_s0009_records_2976_2987
import Definitions.hex_4b.hex_55.Def_Freiman_section14Model
import Mathlib.Data.Fintype.Pi

open Freiman
set_option synthInstance.maxSize 100000
set_option maxRecDepth 100000
namespace M7Section14Sep18
instance (r : CertRectangle) : Decidable (certRectangleValid r) := by
  unfold certRectangleValid
  infer_instance
instance (t : CertThreshold) : Decidable (certThresholdDataValid t) := by
  unfold certThresholdDataValid
  infer_instance
instance (z : CertField) (q : ℚ) : Decidable (certCoefficientBoundValid z q) := by
  unfold certCoefficientBoundValid
  infer_instance
instance (w : CertWitness) : Decidable (certWitnessValid w) := by
  unfold certWitnessValid
  infer_instance
instance (C : Section14Catalog) (S : Section14State) (caseId : ℕ)
    (gs : ℕ × Section14Spec) : Decidable (section14SpecValid C S caseId gs) := by
  unfold section14SpecValid
  infer_instance
instance (C : Section14Catalog) (S : Section14State) (p : Section14Plan) :
    Decidable (section14PlanValid C S p) := by
  unfold section14PlanValid
  infer_instance
instance (outer inner : CertRectangle) : Decidable (section14RectangleContains outer inner) := by
  unfold section14RectangleContains
  infer_instance
instance (C : Section14Catalog) (si : ℕ) (r : Section14Record) :
    Decidable (section14RecordValid C si r) := by
  unfold section14RecordValid
  infer_instance
instance (C : Section14Catalog) (si parent goal : ℕ) (branch : ℤ) :
    Decidable (section14Recorded C si parent goal branch) := by
  unfold section14Recorded
  infer_instance
instance (C : Section14Catalog) (si : ℕ) : Decidable (section14Coverage C si) := by
  unfold section14Coverage
  infer_instance
instance (C : Section14Catalog) (si : ℕ) : Decidable (section14StateValid C si) := by
  unfold section14StateValid
  infer_instance
end M7Section14Sep18

open Freiman
namespace M7Section14Sep18
universe u

theorem all_of_take_drop {α : Type u} (P : α → Prop) (xs : List α) (n : ℕ)
    (ht : ∀ x ∈ xs.take n, P x) (hd : ∀ x ∈ xs.drop n, P x) :
    ∀ x ∈ xs, P x := by
  intro x hx
  have hm : x ∈ xs.take n ++ xs.drop n := by
    simpa only [List.take_append_drop] using hx
  rcases List.mem_append.mp hm with h | h
  · exact ht x h
  · exact hd x h

theorem all_of_chunks {α : Type u} (P : α → Prop) (xs : List α) (lo size : ℕ)
    (ht : ∀ x ∈ (xs.drop lo).take size, P x)
    (hd : ∀ x ∈ xs.drop (lo+size), P x) : ∀ x ∈ xs.drop lo, P x := by
  apply all_of_take_drop P (xs.drop lo) size ht
  simpa only [List.drop_drop] using hd

theorem all_empty {α : Type u} (P : α → Prop) (xs : List α) (h : xs = []) :
    ∀ x ∈ xs, P x := by
  rw [h]
  exact fun x hx => False.elim (List.not_mem_nil hx)
end M7Section14Sep18

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7Section14Sep18
theorem _root_.solution : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ (section14Catalog.records.filter (fun r => decide (9 ∈ r.states))), section14RecordValid section14Catalog 9 r := by
  intro hnum
  let xs := (section14Catalog.records.filter (fun r => decide (9 ∈ r.states)))
  let P := fun r : Section14Record => section14RecordValid section14Catalog 9 r
  have h2987 : ∀ x ∈ xs.drop 2987, P x := by
    apply all_empty P _
    rfl
  have h2976 : ∀ x ∈ xs.drop 2976, P x := by
    apply all_of_chunks P xs 2976 11 (Freiman.section14_s0009_records_2976_2987 hnum)
    exact h2987
  have h2944 : ∀ x ∈ xs.drop 2944, P x := by
    apply all_of_chunks P xs 2944 32 (Freiman.section14_s0009_records_2944_2976 hnum)
    exact h2976
  have h2912 : ∀ x ∈ xs.drop 2912, P x := by
    apply all_of_chunks P xs 2912 32 (Freiman.section14_s0009_records_2912_2944 hnum)
    exact h2944
  have h2880 : ∀ x ∈ xs.drop 2880, P x := by
    apply all_of_chunks P xs 2880 32 (Freiman.section14_s0009_records_2880_2912 hnum)
    exact h2912
  have h2848 : ∀ x ∈ xs.drop 2848, P x := by
    apply all_of_chunks P xs 2848 32 (Freiman.section14_s0009_records_2848_2880 hnum)
    exact h2880
  have h2816 : ∀ x ∈ xs.drop 2816, P x := by
    apply all_of_chunks P xs 2816 32 (Freiman.section14_s0009_records_2816_2848 hnum)
    exact h2848
  have h2784 : ∀ x ∈ xs.drop 2784, P x := by
    apply all_of_chunks P xs 2784 32 (Freiman.section14_s0009_records_2784_2816 hnum)
    exact h2816
  have h2752 : ∀ x ∈ xs.drop 2752, P x := by
    apply all_of_chunks P xs 2752 32 (Freiman.section14_s0009_records_2752_2784 hnum)
    exact h2784
  have h2720 : ∀ x ∈ xs.drop 2720, P x := by
    apply all_of_chunks P xs 2720 32 (Freiman.section14_s0009_records_2720_2752 hnum)
    exact h2752
  have h2688 : ∀ x ∈ xs.drop 2688, P x := by
    apply all_of_chunks P xs 2688 32 (Freiman.section14_s0009_records_2688_2720 hnum)
    exact h2720
  have h2656 : ∀ x ∈ xs.drop 2656, P x := by
    apply all_of_chunks P xs 2656 32 (Freiman.section14_s0009_records_2656_2688 hnum)
    exact h2688
  have h2624 : ∀ x ∈ xs.drop 2624, P x := by
    apply all_of_chunks P xs 2624 32 (Freiman.section14_s0009_records_2624_2656 hnum)
    exact h2656
  have h2592 : ∀ x ∈ xs.drop 2592, P x := by
    apply all_of_chunks P xs 2592 32 (Freiman.section14_s0009_records_2592_2624 hnum)
    exact h2624
  have h2560 : ∀ x ∈ xs.drop 2560, P x := by
    apply all_of_chunks P xs 2560 32 (Freiman.section14_s0009_records_2560_2592 hnum)
    exact h2592
  have h2528 : ∀ x ∈ xs.drop 2528, P x := by
    apply all_of_chunks P xs 2528 32 (Freiman.section14_s0009_records_2528_2560 hnum)
    exact h2560
  have h2496 : ∀ x ∈ xs.drop 2496, P x := by
    apply all_of_chunks P xs 2496 32 (Freiman.section14_s0009_records_2496_2528 hnum)
    exact h2528
  have h2464 : ∀ x ∈ xs.drop 2464, P x := by
    apply all_of_chunks P xs 2464 32 (Freiman.section14_s0009_records_2464_2496 hnum)
    exact h2496
  have h2432 : ∀ x ∈ xs.drop 2432, P x := by
    apply all_of_chunks P xs 2432 32 (Freiman.section14_s0009_records_2432_2464 hnum)
    exact h2464
  have h2400 : ∀ x ∈ xs.drop 2400, P x := by
    apply all_of_chunks P xs 2400 32 (Freiman.section14_s0009_records_2400_2432 hnum)
    exact h2432
  have h2368 : ∀ x ∈ xs.drop 2368, P x := by
    apply all_of_chunks P xs 2368 32 (Freiman.section14_s0009_records_2368_2400 hnum)
    exact h2400
  have h2336 : ∀ x ∈ xs.drop 2336, P x := by
    apply all_of_chunks P xs 2336 32 (Freiman.section14_s0009_records_2336_2368 hnum)
    exact h2368
  have h2304 : ∀ x ∈ xs.drop 2304, P x := by
    apply all_of_chunks P xs 2304 32 (Freiman.section14_s0009_records_2304_2336 hnum)
    exact h2336
  have h2272 : ∀ x ∈ xs.drop 2272, P x := by
    apply all_of_chunks P xs 2272 32 (Freiman.section14_s0009_records_2272_2304 hnum)
    exact h2304
  have h2240 : ∀ x ∈ xs.drop 2240, P x := by
    apply all_of_chunks P xs 2240 32 (Freiman.section14_s0009_records_2240_2272 hnum)
    exact h2272
  have h2208 : ∀ x ∈ xs.drop 2208, P x := by
    apply all_of_chunks P xs 2208 32 (Freiman.section14_s0009_records_2208_2240 hnum)
    exact h2240
  have h2176 : ∀ x ∈ xs.drop 2176, P x := by
    apply all_of_chunks P xs 2176 32 (Freiman.section14_s0009_records_2176_2208 hnum)
    exact h2208
  have h2144 : ∀ x ∈ xs.drop 2144, P x := by
    apply all_of_chunks P xs 2144 32 (Freiman.section14_s0009_records_2144_2176 hnum)
    exact h2176
  have h2112 : ∀ x ∈ xs.drop 2112, P x := by
    apply all_of_chunks P xs 2112 32 (Freiman.section14_s0009_records_2112_2144 hnum)
    exact h2144
  have h2080 : ∀ x ∈ xs.drop 2080, P x := by
    apply all_of_chunks P xs 2080 32 (Freiman.section14_s0009_records_2080_2112 hnum)
    exact h2112
  have h2048 : ∀ x ∈ xs.drop 2048, P x := by
    apply all_of_chunks P xs 2048 32 (Freiman.section14_s0009_records_2048_2080 hnum)
    exact h2080
  have h2016 : ∀ x ∈ xs.drop 2016, P x := by
    apply all_of_chunks P xs 2016 32 (Freiman.section14_s0009_records_2016_2048 hnum)
    exact h2048
  have h1984 : ∀ x ∈ xs.drop 1984, P x := by
    apply all_of_chunks P xs 1984 32 (Freiman.section14_s0009_records_1984_2016 hnum)
    exact h2016
  have h1952 : ∀ x ∈ xs.drop 1952, P x := by
    apply all_of_chunks P xs 1952 32 (Freiman.section14_s0009_records_1952_1984 hnum)
    exact h1984
  have h1920 : ∀ x ∈ xs.drop 1920, P x := by
    apply all_of_chunks P xs 1920 32 (Freiman.section14_s0009_records_1920_1952 hnum)
    exact h1952
  have h1888 : ∀ x ∈ xs.drop 1888, P x := by
    apply all_of_chunks P xs 1888 32 (Freiman.section14_s0009_records_1888_1920 hnum)
    exact h1920
  have h1856 : ∀ x ∈ xs.drop 1856, P x := by
    apply all_of_chunks P xs 1856 32 (Freiman.section14_s0009_records_1856_1888 hnum)
    exact h1888
  have h1824 : ∀ x ∈ xs.drop 1824, P x := by
    apply all_of_chunks P xs 1824 32 (Freiman.section14_s0009_records_1824_1856 hnum)
    exact h1856
  have h1792 : ∀ x ∈ xs.drop 1792, P x := by
    apply all_of_chunks P xs 1792 32 (Freiman.section14_s0009_records_1792_1824 hnum)
    exact h1824
  have h1760 : ∀ x ∈ xs.drop 1760, P x := by
    apply all_of_chunks P xs 1760 32 (Freiman.section14_s0009_records_1760_1792 hnum)
    exact h1792
  have h1728 : ∀ x ∈ xs.drop 1728, P x := by
    apply all_of_chunks P xs 1728 32 (Freiman.section14_s0009_records_1728_1760 hnum)
    exact h1760
  have h1696 : ∀ x ∈ xs.drop 1696, P x := by
    apply all_of_chunks P xs 1696 32 (Freiman.section14_s0009_records_1696_1728 hnum)
    exact h1728
  have h1664 : ∀ x ∈ xs.drop 1664, P x := by
    apply all_of_chunks P xs 1664 32 (Freiman.section14_s0009_records_1664_1696 hnum)
    exact h1696
  have h1632 : ∀ x ∈ xs.drop 1632, P x := by
    apply all_of_chunks P xs 1632 32 (Freiman.section14_s0009_records_1632_1664 hnum)
    exact h1664
  have h1600 : ∀ x ∈ xs.drop 1600, P x := by
    apply all_of_chunks P xs 1600 32 (Freiman.section14_s0009_records_1600_1632 hnum)
    exact h1632
  have h1568 : ∀ x ∈ xs.drop 1568, P x := by
    apply all_of_chunks P xs 1568 32 (Freiman.section14_s0009_records_1568_1600 hnum)
    exact h1600
  have h1536 : ∀ x ∈ xs.drop 1536, P x := by
    apply all_of_chunks P xs 1536 32 (Freiman.section14_s0009_records_1536_1568 hnum)
    exact h1568
  have h1504 : ∀ x ∈ xs.drop 1504, P x := by
    apply all_of_chunks P xs 1504 32 (Freiman.section14_s0009_records_1504_1536 hnum)
    exact h1536
  have h1472 : ∀ x ∈ xs.drop 1472, P x := by
    apply all_of_chunks P xs 1472 32 (Freiman.section14_s0009_records_1472_1504 hnum)
    exact h1504
  have h1440 : ∀ x ∈ xs.drop 1440, P x := by
    apply all_of_chunks P xs 1440 32 (Freiman.section14_s0009_records_1440_1472 hnum)
    exact h1472
  have h1408 : ∀ x ∈ xs.drop 1408, P x := by
    apply all_of_chunks P xs 1408 32 (Freiman.section14_s0009_records_1408_1440 hnum)
    exact h1440
  have h1376 : ∀ x ∈ xs.drop 1376, P x := by
    apply all_of_chunks P xs 1376 32 (Freiman.section14_s0009_records_1376_1408 hnum)
    exact h1408
  have h1344 : ∀ x ∈ xs.drop 1344, P x := by
    apply all_of_chunks P xs 1344 32 (Freiman.section14_s0009_records_1344_1376 hnum)
    exact h1376
  have h1312 : ∀ x ∈ xs.drop 1312, P x := by
    apply all_of_chunks P xs 1312 32 (Freiman.section14_s0009_records_1312_1344 hnum)
    exact h1344
  have h1280 : ∀ x ∈ xs.drop 1280, P x := by
    apply all_of_chunks P xs 1280 32 (Freiman.section14_s0009_records_1280_1312 hnum)
    exact h1312
  have h1248 : ∀ x ∈ xs.drop 1248, P x := by
    apply all_of_chunks P xs 1248 32 (Freiman.section14_s0009_records_1248_1280 hnum)
    exact h1280
  have h1216 : ∀ x ∈ xs.drop 1216, P x := by
    apply all_of_chunks P xs 1216 32 (Freiman.section14_s0009_records_1216_1248 hnum)
    exact h1248
  have h1184 : ∀ x ∈ xs.drop 1184, P x := by
    apply all_of_chunks P xs 1184 32 (Freiman.section14_s0009_records_1184_1216 hnum)
    exact h1216
  have h1152 : ∀ x ∈ xs.drop 1152, P x := by
    apply all_of_chunks P xs 1152 32 (Freiman.section14_s0009_records_1152_1184 hnum)
    exact h1184
  have h1120 : ∀ x ∈ xs.drop 1120, P x := by
    apply all_of_chunks P xs 1120 32 (Freiman.section14_s0009_records_1120_1152 hnum)
    exact h1152
  have h1088 : ∀ x ∈ xs.drop 1088, P x := by
    apply all_of_chunks P xs 1088 32 (Freiman.section14_s0009_records_1088_1120 hnum)
    exact h1120
  have h1056 : ∀ x ∈ xs.drop 1056, P x := by
    apply all_of_chunks P xs 1056 32 (Freiman.section14_s0009_records_1056_1088 hnum)
    exact h1088
  have h1024 : ∀ x ∈ xs.drop 1024, P x := by
    apply all_of_chunks P xs 1024 32 (Freiman.section14_s0009_records_1024_1056 hnum)
    exact h1056
  have h992 : ∀ x ∈ xs.drop 992, P x := by
    apply all_of_chunks P xs 992 32 (Freiman.section14_s0009_records_0992_1024 hnum)
    exact h1024
  have h960 : ∀ x ∈ xs.drop 960, P x := by
    apply all_of_chunks P xs 960 32 (Freiman.section14_s0009_records_0960_0992 hnum)
    exact h992
  have h928 : ∀ x ∈ xs.drop 928, P x := by
    apply all_of_chunks P xs 928 32 (Freiman.section14_s0009_records_0928_0960 hnum)
    exact h960
  have h896 : ∀ x ∈ xs.drop 896, P x := by
    apply all_of_chunks P xs 896 32 (Freiman.section14_s0009_records_0896_0928 hnum)
    exact h928
  have h864 : ∀ x ∈ xs.drop 864, P x := by
    apply all_of_chunks P xs 864 32 (Freiman.section14_s0009_records_0864_0896 hnum)
    exact h896
  have h832 : ∀ x ∈ xs.drop 832, P x := by
    apply all_of_chunks P xs 832 32 (Freiman.section14_s0009_records_0832_0864 hnum)
    exact h864
  have h800 : ∀ x ∈ xs.drop 800, P x := by
    apply all_of_chunks P xs 800 32 (Freiman.section14_s0009_records_0800_0832 hnum)
    exact h832
  have h768 : ∀ x ∈ xs.drop 768, P x := by
    apply all_of_chunks P xs 768 32 (Freiman.section14_s0009_records_0768_0800 hnum)
    exact h800
  have h736 : ∀ x ∈ xs.drop 736, P x := by
    apply all_of_chunks P xs 736 32 (Freiman.section14_s0009_records_0736_0768 hnum)
    exact h768
  have h704 : ∀ x ∈ xs.drop 704, P x := by
    apply all_of_chunks P xs 704 32 (Freiman.section14_s0009_records_0704_0736 hnum)
    exact h736
  have h672 : ∀ x ∈ xs.drop 672, P x := by
    apply all_of_chunks P xs 672 32 (Freiman.section14_s0009_records_0672_0704 hnum)
    exact h704
  have h640 : ∀ x ∈ xs.drop 640, P x := by
    apply all_of_chunks P xs 640 32 (Freiman.section14_s0009_records_0640_0672 hnum)
    exact h672
  have h608 : ∀ x ∈ xs.drop 608, P x := by
    apply all_of_chunks P xs 608 32 (Freiman.section14_s0009_records_0608_0640 hnum)
    exact h640
  have h576 : ∀ x ∈ xs.drop 576, P x := by
    apply all_of_chunks P xs 576 32 (Freiman.section14_s0009_records_0576_0608 hnum)
    exact h608
  have h544 : ∀ x ∈ xs.drop 544, P x := by
    apply all_of_chunks P xs 544 32 (Freiman.section14_s0009_records_0544_0576 hnum)
    exact h576
  have h512 : ∀ x ∈ xs.drop 512, P x := by
    apply all_of_chunks P xs 512 32 (Freiman.section14_s0009_records_0512_0544 hnum)
    exact h544
  have h480 : ∀ x ∈ xs.drop 480, P x := by
    apply all_of_chunks P xs 480 32 (Freiman.section14_s0009_records_0480_0512 hnum)
    exact h512
  have h448 : ∀ x ∈ xs.drop 448, P x := by
    apply all_of_chunks P xs 448 32 (Freiman.section14_s0009_records_0448_0480 hnum)
    exact h480
  have h416 : ∀ x ∈ xs.drop 416, P x := by
    apply all_of_chunks P xs 416 32 (Freiman.section14_s0009_records_0416_0448 hnum)
    exact h448
  have h384 : ∀ x ∈ xs.drop 384, P x := by
    apply all_of_chunks P xs 384 32 (Freiman.section14_s0009_records_0384_0416 hnum)
    exact h416
  have h352 : ∀ x ∈ xs.drop 352, P x := by
    apply all_of_chunks P xs 352 32 (Freiman.section14_s0009_records_0352_0384 hnum)
    exact h384
  have h320 : ∀ x ∈ xs.drop 320, P x := by
    apply all_of_chunks P xs 320 32 (Freiman.section14_s0009_records_0320_0352 hnum)
    exact h352
  have h288 : ∀ x ∈ xs.drop 288, P x := by
    apply all_of_chunks P xs 288 32 (Freiman.section14_s0009_records_0288_0320 hnum)
    exact h320
  have h256 : ∀ x ∈ xs.drop 256, P x := by
    apply all_of_chunks P xs 256 32 (Freiman.section14_s0009_records_0256_0288 hnum)
    exact h288
  have h224 : ∀ x ∈ xs.drop 224, P x := by
    apply all_of_chunks P xs 224 32 (Freiman.section14_s0009_records_0224_0256 hnum)
    exact h256
  have h192 : ∀ x ∈ xs.drop 192, P x := by
    apply all_of_chunks P xs 192 32 (Freiman.section14_s0009_records_0192_0224 hnum)
    exact h224
  have h160 : ∀ x ∈ xs.drop 160, P x := by
    apply all_of_chunks P xs 160 32 (Freiman.section14_s0009_records_0160_0192 hnum)
    exact h192
  have h128 : ∀ x ∈ xs.drop 128, P x := by
    apply all_of_chunks P xs 128 32 (Freiman.section14_s0009_records_0128_0160 hnum)
    exact h160
  have h96 : ∀ x ∈ xs.drop 96, P x := by
    apply all_of_chunks P xs 96 32 (Freiman.section14_s0009_records_0096_0128 hnum)
    exact h128
  have h64 : ∀ x ∈ xs.drop 64, P x := by
    apply all_of_chunks P xs 64 32 (Freiman.section14_s0009_records_0064_0096 hnum)
    exact h96
  have h32 : ∀ x ∈ xs.drop 32, P x := by
    apply all_of_chunks P xs 32 32 (Freiman.section14_s0009_records_0032_0064 hnum)
    exact h64
  have h0 : ∀ x ∈ xs.drop 0, P x := by
    apply all_of_chunks P xs 0 32 (Freiman.section14_s0009_records_0000_0032 hnum)
    exact h32
  simpa only [List.drop_zero] using h0

#print axioms solution
