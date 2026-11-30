-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.abstractAtomRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:38:02.539818+00:00
-- url     : https://prove2.me/submissions/c172a217-da5f-40f8-842c-f7a3b1a1fa20

import Theorems.hex_cd.hex_e3.Thm_Kyprianou_Ch05_WorkerF_doubleWindowSqueeze
import Theorems.hex_b6.hex_d1.Thm_Kyprianou_Ch05_WorkerF_atomWindowRatioLimits
import Theorems.hex_8a.hex_b2.Thm_Kyprianou_Ch05_WorkerF_atomWindowRatioBounds
import Theorems.hex_f1.hex_60.Thm_Kyprianou_Ch05_WorkerF_atomWindowWidthLimits
import Theorems.hex_8c.hex_7e.Thm_Kyprianou_Ch05_WorkerF_backwardRatio
import Theorems.hex_16.hex_6e.Thm_Kyprianou_Ch05_WorkerF_expWindowSlope
import Theorems.hex_43.hex_33.Thm_Kyprianou_Ch05_WorkerF_atomForwardWindow
import Theorems.hex_1b.hex_e8.Thm_Kyprianou_Ch05_WorkerF_atomBackwardWindow
open MeasureTheory Filter Set
open scoped Topology
open Kyprianou.Ch05.WorkerF
set_option autoImplicit false

/-- The creeping density ratio converges by successive small-window squeezes. -/
theorem solution (p H : ℝ → ℝ) (d a : ℝ)
    (hH : ∀ x, 0 ≤ x → 0 < H x)
    (hr : ∀ h, 0 < h → Tendsto (fun x => H (x+h)/H x) atTop
      (nhds (Real.exp (-a*h))))
    (hn : ∀ t, 0 < t → 0 ≤ p t)
    (hs : ∀ x y, 0 < x → 0 < y → p x*p y ≤ p (x+y))
    (hp : Tendsto p (nhdsWithin 0 (Ioi 0)) (nhds 1))
    (hi : ∀ x y, 0 < x → x < y → IntegrableOn p (Ioo x y))
    (hw : ∀ x y, 0 < x → x < y →
      (∫ t in Ioo x y, p t) = d*(H x-H y)) :
    Tendsto (fun x => p x/H x) atTop (nhds (d*a)) := by
  let lc := nhdsWithin (1 : ℝ) (Iio 1)
  let lh := nhdsWithin (0 : ℝ) (Ioi 0)
  have hc : ∀ᶠ c in lc, 0 < c ∧ c < 1 :=
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)
  have hh : ∀ᶠ h in lh, 0 < h := self_mem_nhdsWithin
  have hid : Tendsto (fun c : ℝ => c) lc (nhds 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcl : Tendsto (fun c : ℝ => c*d*a) lc (nhds (d*a)) := by
    have ht := (hid.mul_const d).mul_const a
    simpa only [one_mul] using ht
  have hcr : Tendsto (fun c : ℝ => d*a/c) lc (nhds (d*a)) := by
    have ht : Tendsto (fun c : ℝ => d*a/c) lc (nhds (d*a/1)) :=
      tendsto_const_nhds.div hid (one_ne_zero : (1 : ℝ) ≠ 0)
    simpa only [div_one] using ht
  apply doubleWindowSqueeze lc lh (fun x => p x/H x) (d*a)
    (fun c => c*d*a) (fun c => d*a/c)
    (fun c h => c*d*(Real.exp (a*h)-1)/h)
    (fun c h => d*(1-Real.exp (-a*h))/(h*c))
    (fun c h x => c*d*(H (x-h)/H x-1)/h)
    (fun c h x => d*(1-H (x+h)/H x)/(h*c)) hcl hcr
  · exact Eventually.of_forall fun c =>
      (atomWindowWidthLimits d a c (expWindowSlope a) (expWindowSlope (-a))).1
  · exact Eventually.of_forall fun c =>
      (atomWindowWidthLimits d a c (expWindowSlope a) (expWindowSlope (-a))).2
  · apply Eventually.of_forall
    intro c
    filter_upwards [hh] with h hpos
    exact atomWindowRatioLimits H d a c h (hr h hpos)
      (backwardRatio H a h hH (hr h hpos))
  · filter_upwards [hc] with c hc'
    have hnear : ∀ᶠ t in lh, c < p t := hp.eventually_const_lt hc'.2
    obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hm
    have hs' : ∀ t ∈ Ioo (0 : ℝ) h, c ≤ p t := by
      intro t ht
      exact (hsub ⟨ht.1,ht.2.trans hm.2⟩).le
    filter_upwards [eventually_gt_atTop h] with x hx
    have hx0 : 0 < x := hm.1.trans hx
    have hxh : x < x+h := by linarith [hm.1]
    have hxx : 0 < x-h := sub_pos.mpr hx
    have hxx' : x-h < x := by linarith [hm.1]
    have hf := atomForwardWindow p x h c hx0 hm.1 (hn x hx0) hs hs'
      (hi x (x+h) hx0 hxh)
    have hb := atomBackwardWindow p x h c hx hm.1 hn hs hs'
      (hi (x-h) x hxx hxx')
    rw [hw x (x+h) hx0 hxh] at hf
    rw [hw (x-h) x hxx hxx'] at hb
    exact atomWindowRatioBounds p H d c h x hm.1 hc'.1 (hH x hx0.le) hf
      (by simpa only [mul_assoc] using hb)
