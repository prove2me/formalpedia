-- Prove2me | solution 1 for TaoFivePrimes.rh_high_height_all_zeta_correlations
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T09:24:56.012075+00:00
-- url     : https://prove2.me/submissions/c52e78e8-d3bf-4349-9221-a76273aa6465

import Mathlib
import Definitions.hex_45.hex_a6.Def_TaoFivePrimes_RHHighGammaFourierTable
import Definitions.hex_d9.hex_01.Def_TaoFivePrimes_RHHighZetaCoefficientAssembly
import Theorems.hex_20.hex_4c.Thm_TaoFivePrimes_rh_high_height_zeta_correlation00
import Theorems.hex_3b.hex_71.Thm_TaoFivePrimes_rh_high_height_zeta_correlation01
import Theorems.hex_16.hex_bd.Thm_TaoFivePrimes_rh_high_height_zeta_correlation02
import Theorems.hex_73.hex_60.Thm_TaoFivePrimes_rh_high_height_zeta_correlation03
import Theorems.hex_84.hex_ff.Thm_TaoFivePrimes_rh_high_height_zeta_correlation04
import Theorems.hex_28.hex_9c.Thm_TaoFivePrimes_rh_high_height_zeta_correlation05
import Theorems.hex_e2.hex_59.Thm_TaoFivePrimes_rh_high_height_zeta_correlation06
import Theorems.hex_05.hex_72.Thm_TaoFivePrimes_rh_high_height_zeta_correlation07
import Theorems.hex_bc.hex_0b.Thm_TaoFivePrimes_rh_high_height_zeta_correlation08
import Theorems.hex_fd.hex_10.Thm_TaoFivePrimes_rh_high_height_zeta_correlation09
import Theorems.hex_74.hex_30.Thm_TaoFivePrimes_rh_high_height_zeta_correlation10
import Theorems.hex_a9.hex_c3.Thm_TaoFivePrimes_rh_high_height_zeta_correlation11
import Theorems.hex_bd.hex_59.Thm_TaoFivePrimes_rh_high_height_zeta_correlation12
import Theorems.hex_5f.hex_0a.Thm_TaoFivePrimes_rh_high_height_zeta_correlation13
import Theorems.hex_e5.hex_d7.Thm_TaoFivePrimes_rh_high_height_zeta_correlation14
import Theorems.hex_e4.hex_88.Thm_TaoFivePrimes_rh_high_height_zeta_correlation15
import Theorems.hex_03.hex_d0.Thm_TaoFivePrimes_rh_high_height_zeta_correlation16
import Theorems.hex_3e.hex_32.Thm_TaoFivePrimes_rh_high_height_zeta_correlation17
import Theorems.hex_82.hex_d8.Thm_TaoFivePrimes_rh_high_height_zeta_correlation18
import Theorems.hex_ec.hex_03.Thm_TaoFivePrimes_rh_high_height_zeta_correlation19
import Theorems.hex_88.hex_0b.Thm_TaoFivePrimes_rh_high_height_zeta_correlation20
import Theorems.hex_e9.hex_1e.Thm_TaoFivePrimes_rh_high_height_zeta_correlation21
import Theorems.hex_d2.hex_f1.Thm_TaoFivePrimes_rh_high_height_zeta_correlation22
import Theorems.hex_22.hex_70.Thm_TaoFivePrimes_rh_high_height_zeta_correlation23
theorem solution (k : Nat) (hk:k<24) :
 RHHighZetaCorrelation.output k (RHHighGammaFourierTable.values k)=
  RHHighZetaCorrelation.decode ((RHHighZetaCoefficientAssembly.packets[k]?).getD []) ∧
 ∀j:Nat,j<1954 → |(RHHighZetaCorrelation.sample (RHHighGammaFourierTable.values k) j).1|≤(2:Int)^100 ∧
  |(RHHighZetaCorrelation.sample (RHHighGammaFourierTable.values k) j).2|≤(2:Int)^100 := by
 interval_cases k
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation00
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation01
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation02
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation03
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation04
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation05
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation06
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation07
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation08
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation09
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation10
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation11
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation12
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation13
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation14
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation15
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation16
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation17
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation18
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation19
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation20
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation21
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation22
 · simpa only[RHHighGammaFourierTable.values,RHHighGammaFourierTable.packets,RHHighZetaCoefficientAssembly.packets,
   List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using TaoFivePrimes.rh_high_height_zeta_correlation23
