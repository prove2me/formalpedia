-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.cumulant_exponential_squeeze
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:53:09.582682+00:00
-- url     : https://prove2.me/submissions/0f0a6772-d48d-42fe-9d9b-1742228ca6e8

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hn : ∀ r : Time, 0 ≤ Mechanism.psi T r)
    (θ : Time) (a b : ℝ)
    (hb : ∀ v : ℝ, 0 ≤ v → v ≤ (θ : ℝ) →
      a * v ≤ Mechanism.psi T v.toNNReal ∧ Mechanism.psi T v.toNNReal ≤ b * v)
    (t : ℝ) (ht : 0 ≤ t) :
    (θ : ℝ) * Real.exp (-b*t) ≤ u t θ ∧ u t θ ≤ (θ : ℝ) * Real.exp (-a*t) := by
  let v := fun s : ℝ => u s θ
  let ψ := fun r : ℝ => Mechanism.psi T r.toNNReal
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt v (-ψ (v s)) s :=
    (hu.2 s hs.le θ).2.hasDerivAt (Ici_mem_nhds hs)
  have hV : ContinuousOn v (Ici 0) := fun s hs => (hu.2 s hs θ).2.continuousWithinAt
  have hDec : AntitoneOn v (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hV ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (hD s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hD s hs).deriv]
      exact neg_nonpos.mpr (hn _)
  have hv (s : ℝ) (hs : 0 ≤ s) : 0 ≤ v s ∧ v s ≤ (θ : ℝ) :=
    ⟨(hu.2 s hs θ).1, (hDec (show (0 : ℝ) ∈ Ici 0 by simp) hs hs).trans_eq (hu.1 θ)⟩
  let G := fun c s : ℝ => Real.exp (c*s) * v s
  have hGc (c : ℝ) : ContinuousOn (G c) (Ici 0) := by
    have H : Continuous (fun s : ℝ => Real.exp (c*s)) := by fun_prop
    exact H.continuousOn.mul hV
  have hGd (c s : ℝ) (hs : 0 < s) :
      HasDerivAt (G c) (Real.exp (c*s) * (c*v s - ψ (v s))) s := by
    have hc : HasDerivAt (fun r : ℝ => c*r) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have hh := hc.exp.mul (hD s hs)
    have he : (Real.exp (c*s) * c) * v s + Real.exp (c*s) * (-ψ (v s)) =
        Real.exp (c*s) * (c*v s - ψ (v s)) := by ring
    rw [← he]
    exact hh
  have hdiff (c : ℝ) : DifferentiableOn ℝ (G c) (interior (Ici 0)) := by
    intro s hs
    rw [interior_Ici] at hs
    exact (hGd c s hs).differentiableAt.differentiableWithinAt
  have hLo : MonotoneOn (G b) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (hGc b) (hdiff b) ?_
    intro s hs
    rw [interior_Ici] at hs
    rw [(hGd b s hs).deriv]
    have H := hv s hs.le
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hb _ H.1 H.2).2)
  have hHi : AntitoneOn (G a) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (hGc a) (hdiff a) ?_
    intro s hs
    rw [interior_Ici] at hs
    rw [(hGd a s hs).deriv]
    have H := hv s hs.le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hb _ H.1 H.2).1)
  have h0 (c : ℝ) : G c 0 = (θ : ℝ) := by simp [G,v,hu.1 θ]
  have H := hLo (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  have J := hHi (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  rw [h0] at H J
  constructor
  · have X := (div_le_iff₀ (Real.exp_pos (b*t))).mpr (by simpa [G,mul_comm] using H)
    simpa [div_eq_mul_inv,← Real.exp_neg,neg_mul,v] using X
  · have X := (le_div_iff₀ (Real.exp_pos (a*t))).mpr (by simpa [G,mul_comm] using J)
    simpa [div_eq_mul_inv,← Real.exp_neg,neg_mul,v] using X
