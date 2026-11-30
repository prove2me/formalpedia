-- Prove2me | solution 1 for OAI.SevenEighths.PNT.retained_ratio_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T22:55:42.713825+00:00
-- url     : https://prove2.me/submissions/cdf300fe-035b-401c-8810-b38809655ca5

import Definitions.hex_e7.hex_cc.Def_OAI_NumberTheory_DirichletL_PrimeCounting_Progressions
import Definitions.hex_74.hex_b7.Def_OAI_NumberTheory_DirichletL_PrimeCounting_PrimeMass
import Theorems.hex_70.hex_70.Thm_OAI_SevenEighths_PNT_cumsum_div_tendsto_zero_of_summable_div
import Theorems.hex_47.hex_c9.Thm_F_add
import Theorems.hex_f9.hex_3e.Thm_F_mul
import Theorems.hex_9c.hex_e4.Thm_F_neg
import Theorems.hex_57.hex_fa.Thm_F_sub
import Theorems.hex_69.hex_c4.Thm_OAI_QRH_b83dbbd_deriv_ofReal
import Theorems.hex_cd.hex_c6.Thm_W21_hf
import Theorems.hex_98.hex_af.Thm_cumsum_zero
import Theorems.hex_0a.hex_67.Thm_nabla_cumsum
import Theorems.hex_c6.hex_59.Thm_nabla_mul
import Theorems.hex_d5.hex_46.Thm_nnabla_mul
import Theorems.hex_f9.hex_72.Thm_toSchwartz_apply
attribute [local simp] F_add
attribute [local simp] F_mul
attribute [local simp] F_neg
attribute [local simp] F_sub
attribute [local simp] OAI.QRH_b83dbbd.deriv_ofReal
attribute [local simp] cumsum_zero
attribute [local simp] nabla_cumsum
attribute [local simp] nabla_mul
attribute [local simp] nnabla_mul
attribute [local simp] toSchwartz_apply



set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.PNT
open Filter ArithmeticFunction
open scoped Topology BigOperators
namespace OAI.SevenEighths.PNT
theorem _root_.solution {f : ℕ → ℝ} {A : ℝ} (keep : ℕ → Prop)
    [DecidablePred keep] (hf : ∀ n, 0 ≤ f n) (hzero : f 0 = 0)
    (hmass : Tendsto (fun N : ℕ => cumsum f N / N) atTop (𝓝 A))
    (hremainder : Summable (fun n => (if keep n then 0 else f n) / n)) :
    Tendsto (fun N : ℕ => cumsum (fun n => if keep n then f n else 0) N / N)
      atTop (𝓝 A) := by
  have hrem := cumsum_div_tendsto_zero_of_summable_div
    (f := fun n => if keep n then 0 else f n)
    (fun n => by split_ifs <;> first | exact le_rfl | exact hf n)
    (by simp [hzero]) hremainder
  have h := hmass.sub hrem
  have heq (N : ℕ) :
      cumsum f N / N - cumsum (fun n => if keep n then 0 else f n) N / N =
      cumsum (fun n => if keep n then f n else 0) N / N := by
    rw [← sub_div]
    congr 1
    simp only [cumsum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs <;> simp
  simpa only [heq, sub_zero] using h
end OAI.SevenEighths.PNT
