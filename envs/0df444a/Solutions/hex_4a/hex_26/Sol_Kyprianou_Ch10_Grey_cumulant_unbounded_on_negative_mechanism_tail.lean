-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.cumulant_unbounded_on_negative_mechanism_tail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:53:20.695762+00:00
-- url     : https://prove2.me/submissions/4a6f862a-ba07-4c81-94eb-879add3ce9c0

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_cd.hex_db.Thm_Kyprianou_Ch10_Grey_nonnegative_derivative_prevents_downcross

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hneg : Kyprianou.Ch10.StageD.EventuallyNegative T)
    (t : Time) : Tendsto (u (t : ℝ)) atTop atTop := by
  obtain ⟨m,hm,hmL⟩ := hneg
  have hn : ∀ᶠ θ : Time in atTop, (Mechanism.psi T θ : EReal) < (0 : EReal) :=
    hmL.eventually_lt tendsto_const_nhds hm
  obtain ⟨A,hA⟩ := eventually_atTop.mp hn
  refine tendsto_atTop.2 (fun c => ?_)
  let a : ℝ := max c (A : ℝ)
  let b : ℝ := a + 1
  have hab : a < b := by dsimp [b]; linarith
  have haa : (A : ℝ) ≤ a := le_max_right _ _
  have hc : c ≤ a := le_max_left _ _
  have hb : 0 ≤ b := A.coe_nonneg.trans (haa.trans hab.le)
  filter_upwards [eventually_ge_atTop (Real.toNNReal b)] with θ hθ
  have hθ' : b ≤ (θ : ℝ) := by
    rw [← Real.coe_toNNReal b hb]
    exact_mod_cast hθ
  have hcont : ContinuousOn (fun r => u r θ) (Icc (0 : ℝ) (t : ℝ)) :=
    fun r hr => ((hu.2 r hr.1 θ).2.continuousWithinAt).mono (fun _ hs => hs.1)
  have hderiv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (t : ℝ)) :
      HasDerivAt (fun s => u s θ) (-Mechanism.psi T (Real.toNNReal (u r θ))) r :=
    (hu.2 r hr.1.le θ).2.hasDerivAt (Ici_mem_nhds hr.1)
  have hsign (r : ℝ) (_ : r ∈ Ioo (0 : ℝ) (t : ℝ)) (hr : u r θ ∈ Icc a b) :
      0 ≤ -Mechanism.psi T (Real.toNNReal (u r θ)) := by
    have hAr : A ≤ Real.toNNReal (u r θ) := by
      have hr0 : 0 ≤ u r θ := A.coe_nonneg.trans (haa.trans hr.1)
      exact_mod_cast (show (A : ℝ) ≤ (Real.toNNReal (u r θ) : ℝ) by
        rw [Real.coe_toNNReal _ hr0]; exact haa.trans hr.1)
    have h := hA _ hAr
    exact neg_nonneg.mpr (by exact_mod_cast h.le)
  exact hc.trans (Kyprianou.Ch10.Grey.nonnegative_derivative_prevents_downcross
    (fun r => u r θ) (fun r => -Mechanism.psi T (Real.toNNReal (u r θ)))
    t.coe_nonneg hcont hderiv hsign hab (by simpa only [hu.1] using hθ')).le
