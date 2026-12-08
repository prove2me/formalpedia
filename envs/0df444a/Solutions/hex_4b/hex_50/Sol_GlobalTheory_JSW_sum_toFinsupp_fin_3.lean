-- Prove2me | solution 3 for GlobalTheory.JSW.sum_toFinsupp_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:13.958255+00:00
-- url     : https://prove2.me/submissions/c5ec4e58-bcd5-4ebe-8f87-24b7db35daaf

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MkSumProdHsymmMulProdOneSub
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open GlobalTheory GlobalTheory.JSW
theorem solution {n : ℕ} (s : Multiset (Fin n)) :
    ∑ i, Multiset.toFinsupp s i = Multiset.card s := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Multiset.toFinsupp; try unfold Multiset.card; first | rfl | omega | ring | norm_num | simp_all | grind)
