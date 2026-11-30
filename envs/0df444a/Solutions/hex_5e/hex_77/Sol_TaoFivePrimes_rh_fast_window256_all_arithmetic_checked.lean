-- Prove2me | solution 1 for TaoFivePrimes.rh_fast_window256_all_arithmetic_checked
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-16T12:39:16.965189+00:00
-- url     : https://prove2.me/submissions/856852dc-b2db-42b4-9ef4-986955adf543

import Mathlib.Tactic.IntervalCases
import Definitions.hex_97.hex_63.Def_TaoFivePrimes_RHFastWindow256CompactReference
import Theorems.hex_51.hex_49.Thm_TaoFivePrimes_rh_fast_window256_compact_base_block
import Theorems.hex_8d.hex_30.Thm_TaoFivePrimes_rh_fast_window256_compact_block01
import Theorems.hex_22.hex_fb.Thm_TaoFivePrimes_rh_fast_window256_compact_block02
import Theorems.hex_e0.hex_b0.Thm_TaoFivePrimes_rh_fast_window256_compact_block03
import Theorems.hex_ee.hex_4c.Thm_TaoFivePrimes_rh_fast_window256_compact_block04
import Theorems.hex_ea.hex_f6.Thm_TaoFivePrimes_rh_fast_window256_compact_block05
import Theorems.hex_c6.hex_1c.Thm_TaoFivePrimes_rh_fast_window256_compact_block06
import Theorems.hex_07.hex_1e.Thm_TaoFivePrimes_rh_fast_window256_compact_block07
import Theorems.hex_bc.hex_86.Thm_TaoFivePrimes_rh_fast_window256_compact_block08
import Theorems.hex_a7.hex_98.Thm_TaoFivePrimes_rh_fast_window256_compact_block09
import Theorems.hex_96.hex_50.Thm_TaoFivePrimes_rh_fast_window256_compact_block10
import Theorems.hex_36.hex_23.Thm_TaoFivePrimes_rh_fast_window256_compact_block11
import Theorems.hex_3c.hex_61.Thm_TaoFivePrimes_rh_fast_window256_compact_block12
import Theorems.hex_d9.hex_4e.Thm_TaoFivePrimes_rh_fast_window256_compact_block13
import Theorems.hex_32.hex_a4.Thm_TaoFivePrimes_rh_fast_window256_compact_block14
import Theorems.hex_ed.hex_af.Thm_TaoFivePrimes_rh_fast_window256_compact_block15
import Theorems.hex_63.hex_1f.Thm_TaoFivePrimes_rh_fast_window256_compact_block16
import Theorems.hex_cf.hex_e4.Thm_TaoFivePrimes_rh_fast_window256_compact_block17
import Theorems.hex_db.hex_56.Thm_TaoFivePrimes_rh_fast_window256_compact_block18
import Theorems.hex_36.hex_74.Thm_TaoFivePrimes_rh_fast_window256_compact_block19
import Theorems.hex_0a.hex_80.Thm_TaoFivePrimes_rh_fast_window256_compact_block20
import Theorems.hex_df.hex_41.Thm_TaoFivePrimes_rh_fast_window256_compact_block21
import Theorems.hex_b3.hex_a9.Thm_TaoFivePrimes_rh_fast_window256_compact_block22
import Theorems.hex_11.hex_fa.Thm_TaoFivePrimes_rh_fast_window256_compact_block23
import Theorems.hex_4b.hex_a6.Thm_TaoFivePrimes_rh_fast_window256_compact_block24
import Theorems.hex_a0.hex_0f.Thm_TaoFivePrimes_rh_fast_window256_compact_block25
import Theorems.hex_7e.hex_f2.Thm_TaoFivePrimes_rh_fast_window256_compact_block26
import Theorems.hex_19.hex_1b.Thm_TaoFivePrimes_rh_fast_window256_compact_block27
import Theorems.hex_46.hex_ac.Thm_TaoFivePrimes_rh_fast_window256_compact_block28
import Theorems.hex_ae.hex_d7.Thm_TaoFivePrimes_rh_fast_window256_compact_block29
import Theorems.hex_59.hex_1e.Thm_TaoFivePrimes_rh_fast_window256_compact_block30
import Theorems.hex_0a.hex_77.Thm_TaoFivePrimes_rh_fast_window256_compact_block31
import Theorems.hex_4b.hex_63.Thm_TaoFivePrimes_rh_fast_window256_compact_block32
import Theorems.hex_07.hex_95.Thm_TaoFivePrimes_rh_fast_window256_compact_block33
import Theorems.hex_d9.hex_df.Thm_TaoFivePrimes_rh_fast_window256_compact_block34
import Theorems.hex_bb.hex_ee.Thm_TaoFivePrimes_rh_fast_window256_compact_block35
import Theorems.hex_f8.hex_dc.Thm_TaoFivePrimes_rh_fast_window256_compact_block36
import Theorems.hex_7a.hex_e4.Thm_TaoFivePrimes_rh_fast_window256_compact_block37
import Theorems.hex_fb.hex_2d.Thm_TaoFivePrimes_rh_fast_window256_compact_block38
import Theorems.hex_28.hex_2a.Thm_TaoFivePrimes_rh_fast_window256_compact_block39
import Theorems.hex_9e.hex_6f.Thm_TaoFivePrimes_rh_fast_window256_compact_block40
import Theorems.hex_9c.hex_e7.Thm_TaoFivePrimes_rh_fast_window256_compact_block41
import Theorems.hex_f3.hex_b4.Thm_TaoFivePrimes_rh_fast_window256_compact_block42
import Theorems.hex_19.hex_16.Thm_TaoFivePrimes_rh_fast_window256_compact_block43
import Theorems.hex_d4.hex_47.Thm_TaoFivePrimes_rh_fast_window256_compact_block44
import Theorems.hex_a9.hex_b7.Thm_TaoFivePrimes_rh_fast_window256_compact_block45
import Theorems.hex_f9.hex_29.Thm_TaoFivePrimes_rh_fast_window256_compact_block46
import Theorems.hex_9f.hex_6f.Thm_TaoFivePrimes_rh_fast_window256_compact_block47
import Theorems.hex_34.hex_cc.Thm_TaoFivePrimes_rh_fast_window256_compact_block48
import Theorems.hex_d7.hex_81.Thm_TaoFivePrimes_rh_fast_window256_compact_block49
import Theorems.hex_4e.hex_ff.Thm_TaoFivePrimes_rh_fast_window256_compact_block50
import Theorems.hex_17.hex_84.Thm_TaoFivePrimes_rh_fast_window256_compact_block51
import Theorems.hex_33.hex_5b.Thm_TaoFivePrimes_rh_fast_window256_compact_block52
import Theorems.hex_3c.hex_ea.Thm_TaoFivePrimes_rh_fast_window256_compact_block53
import Theorems.hex_2a.hex_40.Thm_TaoFivePrimes_rh_fast_window256_compact_block54
import Theorems.hex_54.hex_5b.Thm_TaoFivePrimes_rh_fast_window256_compact_block55
import Theorems.hex_4e.hex_91.Thm_TaoFivePrimes_rh_fast_window256_compact_block56
import Theorems.hex_be.hex_0a.Thm_TaoFivePrimes_rh_fast_window256_compact_block57
import Theorems.hex_b2.hex_26.Thm_TaoFivePrimes_rh_fast_window256_compact_block58
import Theorems.hex_fd.hex_40.Thm_TaoFivePrimes_rh_fast_window256_compact_block59
import Theorems.hex_33.hex_b9.Thm_TaoFivePrimes_rh_fast_window256_compact_block60
import Theorems.hex_ff.hex_82.Thm_TaoFivePrimes_rh_fast_window256_compact_block61
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace RHFastCheckedComposition256Proof
lemma member (a n:Nat) (h:RHFastWindow256CompactReference.block a n=true) (j:Nat) (hlo:a ≤ j) (hhi:j<a+n) :
 RHFastWindow256CompactReference.checked j=true := by
 have hr:j-a<n:=by omega
 have he:a+(j-a)=j:=by omega
 have hm:=List.all_eq_true.mp h (j-a) (List.mem_range.mpr hr)
 change RHFastWindow256CompactReference.checked (a+(j-a))=true at hm
 rwa [he] at hm
end RHFastCheckedComposition256Proof

theorem solution (j:Nat) (hj:j<1954) : RHFastWindow256CompactReference.checked j=true := by
 have hb:j/32<62:=by omega
 generalize he:j/32=b at hb
 interval_cases b
 · exact RHFastCheckedComposition256Proof.member 0 32 TaoFivePrimes.rh_fast_window256_compact_base_block j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 32 32 TaoFivePrimes.rh_fast_window256_compact_block01 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 64 32 TaoFivePrimes.rh_fast_window256_compact_block02 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 96 32 TaoFivePrimes.rh_fast_window256_compact_block03 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 128 32 TaoFivePrimes.rh_fast_window256_compact_block04 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 160 32 TaoFivePrimes.rh_fast_window256_compact_block05 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 192 32 TaoFivePrimes.rh_fast_window256_compact_block06 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 224 32 TaoFivePrimes.rh_fast_window256_compact_block07 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 256 32 TaoFivePrimes.rh_fast_window256_compact_block08 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 288 32 TaoFivePrimes.rh_fast_window256_compact_block09 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 320 32 TaoFivePrimes.rh_fast_window256_compact_block10 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 352 32 TaoFivePrimes.rh_fast_window256_compact_block11 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 384 32 TaoFivePrimes.rh_fast_window256_compact_block12 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 416 32 TaoFivePrimes.rh_fast_window256_compact_block13 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 448 32 TaoFivePrimes.rh_fast_window256_compact_block14 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 480 32 TaoFivePrimes.rh_fast_window256_compact_block15 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 512 32 TaoFivePrimes.rh_fast_window256_compact_block16 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 544 32 TaoFivePrimes.rh_fast_window256_compact_block17 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 576 32 TaoFivePrimes.rh_fast_window256_compact_block18 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 608 32 TaoFivePrimes.rh_fast_window256_compact_block19 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 640 32 TaoFivePrimes.rh_fast_window256_compact_block20 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 672 32 TaoFivePrimes.rh_fast_window256_compact_block21 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 704 32 TaoFivePrimes.rh_fast_window256_compact_block22 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 736 32 TaoFivePrimes.rh_fast_window256_compact_block23 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 768 32 TaoFivePrimes.rh_fast_window256_compact_block24 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 800 32 TaoFivePrimes.rh_fast_window256_compact_block25 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 832 32 TaoFivePrimes.rh_fast_window256_compact_block26 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 864 32 TaoFivePrimes.rh_fast_window256_compact_block27 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 896 32 TaoFivePrimes.rh_fast_window256_compact_block28 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 928 32 TaoFivePrimes.rh_fast_window256_compact_block29 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 960 32 TaoFivePrimes.rh_fast_window256_compact_block30 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 992 32 TaoFivePrimes.rh_fast_window256_compact_block31 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1024 32 TaoFivePrimes.rh_fast_window256_compact_block32 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1056 32 TaoFivePrimes.rh_fast_window256_compact_block33 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1088 32 TaoFivePrimes.rh_fast_window256_compact_block34 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1120 32 TaoFivePrimes.rh_fast_window256_compact_block35 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1152 32 TaoFivePrimes.rh_fast_window256_compact_block36 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1184 32 TaoFivePrimes.rh_fast_window256_compact_block37 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1216 32 TaoFivePrimes.rh_fast_window256_compact_block38 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1248 32 TaoFivePrimes.rh_fast_window256_compact_block39 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1280 32 TaoFivePrimes.rh_fast_window256_compact_block40 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1312 32 TaoFivePrimes.rh_fast_window256_compact_block41 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1344 32 TaoFivePrimes.rh_fast_window256_compact_block42 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1376 32 TaoFivePrimes.rh_fast_window256_compact_block43 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1408 32 TaoFivePrimes.rh_fast_window256_compact_block44 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1440 32 TaoFivePrimes.rh_fast_window256_compact_block45 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1472 32 TaoFivePrimes.rh_fast_window256_compact_block46 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1504 32 TaoFivePrimes.rh_fast_window256_compact_block47 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1536 32 TaoFivePrimes.rh_fast_window256_compact_block48 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1568 32 TaoFivePrimes.rh_fast_window256_compact_block49 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1600 32 TaoFivePrimes.rh_fast_window256_compact_block50 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1632 32 TaoFivePrimes.rh_fast_window256_compact_block51 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1664 32 TaoFivePrimes.rh_fast_window256_compact_block52 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1696 32 TaoFivePrimes.rh_fast_window256_compact_block53 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1728 32 TaoFivePrimes.rh_fast_window256_compact_block54 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1760 32 TaoFivePrimes.rh_fast_window256_compact_block55 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1792 32 TaoFivePrimes.rh_fast_window256_compact_block56 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1824 32 TaoFivePrimes.rh_fast_window256_compact_block57 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1856 32 TaoFivePrimes.rh_fast_window256_compact_block58 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1888 32 TaoFivePrimes.rh_fast_window256_compact_block59 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1920 32 TaoFivePrimes.rh_fast_window256_compact_block60 j (by omega) (by omega)
 · exact RHFastCheckedComposition256Proof.member 1952 2 TaoFivePrimes.rh_fast_window256_compact_block61 j (by omega) (by omega)
#print axioms solution
