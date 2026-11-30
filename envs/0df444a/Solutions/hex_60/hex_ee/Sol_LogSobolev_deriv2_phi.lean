-- Prove2me | solution 1 for LogSobolev.deriv2_phi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:00:37.968599+00:00
-- url     : https://prove2.me/submissions/89e367b2-e56b-40ca-9a77-41abd1f93031

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_55.hex_84.Thm_LogSobolev_deriv_phi
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.phi_zero

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv phi) t = 2 / (1 - t^2) := by
  have h1 : 0 < 1 + t := by linarith [ht.1]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  have hdiff : (fun s => deriv phi s) =ᶠ[𝓝 t] (fun s => log (1 + s) - log (1 - s)) := by
    have hopen : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    filter_upwards [hopen] with s hs
    exact deriv_phi hs
  rw [Filter.EventuallyEq.deriv_eq hdiff]
  have hd1 : DifferentiableAt ℝ (fun s => 1 + s) t := differentiableAt_id.const_add 1
  have hd2 : DifferentiableAt ℝ (fun s => 1 - s) t := differentiableAt_id.const_sub 1
  have hlog1_diff : DifferentiableAt ℝ (fun s => log (1 + s)) t := (differentiableAt_log h1.ne').comp t hd1
  have hlog2_diff : DifferentiableAt ℝ (fun s => log (1 - s)) t := (differentiableAt_log h2.ne').comp t hd2
  have h_deriv_sub : deriv (fun s => log (1 + s) - log (1 - s)) t =
      deriv (fun s => log (1 + s)) t - deriv (fun s => log (1 - s)) t :=
    deriv_sub hlog1_diff hlog2_diff
  rw [h_deriv_sub, deriv.log hd1 h1.ne', deriv.log hd2 h2.ne']
  have dd1 : deriv (fun s => 1 + s) t = 1 := by
    have hd : HasDerivAt (fun s => 1 + s) 1 t := by
      simpa [id] using (hasDerivAt_id t).const_add (1 : ℝ)
    exact hd.deriv
  have dd2 : deriv (fun s => 1 - s) t = -1 := by
    have hd : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa [id] using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact hd.deriv
  rw [dd1, dd2]
  have h3 : (1 : ℝ) - t ^ 2 = (1 + t) * (1 - t) := by ring
  rw [h3]
  field_simp [h1.ne', h2.ne']
  ring
end LogSobolev
