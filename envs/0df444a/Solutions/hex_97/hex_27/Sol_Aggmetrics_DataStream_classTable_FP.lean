-- Prove2me | solution 1 for Aggmetrics.DataStream.classTable_FP
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T10:04:02.497707+00:00
-- url     : https://prove2.me/submissions/973c6c4f-6d85-401e-b1a9-1ed2fa9defd6

import Definitions.hex_4d.hex_e4.Def_Aggmetrics_Basic
import Definitions.hex_54.hex_8e.Def_Aggmetrics_DataStreamTemporal
import Theorems.hex_f3.hex_ae.Thm_Aggmetrics_DataStream_classTable_apply
import Theorems.hex_54.hex_24.Thm_Aggmetrics_DataStream_sel_zero
import Theorems.hex_ab.hex_a7.Thm_Aggmetrics_DataStream_sel_one
import Theorems.hex_6c.hex_bf.Thm_Aggmetrics_DataStream_sum_ne_mul

set_option autoImplicit true
open Finset Matrix
open Aggmetrics Aggmetrics.DataStream
namespace Aggmetrics.DataStream
theorem _root_.solution {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    classTable C j 1 0 = ∑ a ∈ univ.erase j, C a j := by
  rw [classTable_apply]
  have : ∀ b, (∑ a, sel j 1 a * C a b) = ∑ a ∈ univ.erase j, C a b := fun b => by
    simp only [sel_one]
    exact sum_ne_mul (fun a => C a b) j
  simp only [this, sel_zero]
  simp
end Aggmetrics.DataStream
