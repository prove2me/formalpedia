-- Prove2me | solution 1 for TaoFivePrimes.rh_batch01_height_all_zeta_correlations
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-16T16:10:13.603966+00:00
-- url     : https://prove2.me/submissions/54bf575d-ee99-44d3-b757-6c40ebf727bc

import Mathlib
import Definitions.hex_e5.hex_28.Def_TaoFivePrimes_RHBatch01GammaFourierTable
import Definitions.hex_a0.hex_77.Def_TaoFivePrimes_RHBatch01ZetaCoefficientAssembly
import Theorems.hex_7b.hex_34.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation00
import Theorems.hex_93.hex_b5.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation01
import Theorems.hex_9c.hex_44.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation02
import Theorems.hex_18.hex_53.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation03
import Theorems.hex_25.hex_49.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation04
import Theorems.hex_08.hex_37.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation05
import Theorems.hex_b2.hex_7b.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation06
import Theorems.hex_92.hex_34.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation07
import Theorems.hex_63.hex_1f.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation08
import Theorems.hex_50.hex_05.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation09
import Theorems.hex_8a.hex_7d.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation10
import Theorems.hex_30.hex_3d.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation11
import Theorems.hex_6e.hex_59.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation12
import Theorems.hex_19.hex_80.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation13
import Theorems.hex_70.hex_c0.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation14
import Theorems.hex_0e.hex_34.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation15
import Theorems.hex_e4.hex_8b.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation16
import Theorems.hex_d4.hex_dc.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation17
import Theorems.hex_ae.hex_8a.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation18
import Theorems.hex_d4.hex_0a.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation19
import Theorems.hex_bb.hex_15.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation20
import Theorems.hex_66.hex_0c.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation21
import Theorems.hex_8d.hex_55.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation22
import Theorems.hex_6a.hex_8a.Thm_TaoFivePrimes_rh_batch01_height_zeta_correlation23
theorem solution (k : Nat) (hk:k<24) :
 RHBatch01ZetaCorrelation.output k (RHBatch01GammaFourierTable.values k)=
  RHBatch01ZetaCorrelation.decode ((RHBatch01ZetaCoefficientAssembly.packets[k]?).getD []) ∧
 ∀j:Nat,j<1954 → |(RHBatch01ZetaCorrelation.sample (RHBatch01GammaFourierTable.values k) j).1|≤(2:Int)^100 ∧
  |(RHBatch01ZetaCorrelation.sample (RHBatch01GammaFourierTable.values k) j).2|≤(2:Int)^100 := by
 interval_cases k
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation00
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation01
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation02
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation03
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation04
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation05
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation06
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation07
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation08
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation09
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation10
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation11
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation12
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation13
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation14
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation15
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation16
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation17
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation18
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation19
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation20
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation21
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation22
 · simpa only[RHBatch01GammaFourierTable.values,RHBatch01GammaFourierTable.packets,RHBatch01ZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_batch01_height_zeta_correlation23
#print axioms solution
