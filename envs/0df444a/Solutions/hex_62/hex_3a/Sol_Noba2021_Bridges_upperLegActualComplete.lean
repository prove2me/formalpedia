-- Prove2me | solution 1 for Noba2021.Bridges.upperLegActualComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:04:16.794408+00:00
-- url     : https://prove2.me/submissions/b81d1ba1-5978-4568-832b-3bdc074601f2

import Theorems.hex_91.hex_2f.Thm_Noba2021_Bridges_upperLegActualPrefix
import Theorems.hex_9f.hex_0a.Thm_Noba2021_Bridges_upperLegOppositeContact
import Theorems.hex_19.hex_41.Thm_Noba2021_Bridges_strictCrossingAnchorFacts
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s : ℝ) (hs : 0 ≤ s) (hY : PathHyp Y a) (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hstart : Y s-L s+R s=a)
    (hdriver : ∀ d : ℝ≥0, Y (s+d)=Y s+p d) :
    let τ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    (∀ T≥s, ((T-s).toNNReal:WithTop ℝ≥0)<τ →
      R T=R s) ∧
    (∀ d : ℝ≥0, τ=(d:WithTop ℝ≥0) →
      0<d ∧ Y (s+d)-L (s+d)+R (s+d)=0 ∧ L (s+d)=leftLim L (s+d)) := by
  dsimp only
  let S := LevyExtrema.SBA.runSup p
  let f (t : ℝ≥0) := S t-p t
  let τ := firstAbove (fun t (_ : Unit) => f t) a ()
  have H := Noba2021.Bridges.runningSupForCadlag p hp h0
  have hc (t : ℝ≥0) : ContinuousWithinAt f (Ici t) t := (H.2.2 t).sub (hp t).1
  have hC := Noba2021.Bridges.strictCrossingAnchorFacts f a hc
  have hP (t : ℝ) : Y (max s t)+(-L s+R s)=a+p (t-s).toNNReal := by
    rcases le_or_gt t s with h|h
    · rw [max_eq_left h,Real.toNNReal_of_nonpos (sub_nonpos.mpr h),h0,add_zero]
      linarith
    · rw [max_eq_right h.le]
      have ht : s+((t-s).toNNReal:ℝ)=t := by
        rw [Real.coe_toNNReal (t-s) (sub_nonneg.mpr h.le)]
        ring
      have hh := hdriver (t-s).toNNReal
      rw [ht] at hh
      rw [hh]
      linarith
  have hPrefix (T : ℝ) (ht : ((T-s).toNNReal:WithTop ℝ≥0)<τ) :=
    Noba2021.Bridges.upperLegActualPrefix Y p hp h0 a s T hs hY L R hB hL hR hP ht
  refine ⟨fun T hT ht => (hPrefix T ht T ⟨hT,le_rfl⟩).2,?_⟩
  intro d hτ
  change τ=(d:WithTop ℝ≥0) at hτ
  have hd : 0<d := by
    by_contra! h
    have hz : d=0 := le_antisymm h zero_le
    have h' := hC.2.2 d hτ
    have hS0 : S 0=0 := by unfold S LevyExtrema.SBA.runSup; rw [Icc_self,image_singleton,csSup_singleton,h0]
    simp only [f,hz,hS0,h0,sub_self] at h'
    exact hY.pos.not_ge h'
  have hopp := hC.2.2 d hτ
  have hpath (T : ℝ) (ht : T∈Ico s (s+d)) :
      L T=L s+S (T-s).toNNReal ∧ R T=R s := by
    have hh : (T-s).toNNReal<d := by
      have hd' : (0:ℝ)<d := by exact_mod_cast hd
      have H' := (Real.toNNReal_lt_toNNReal_iff hd').mpr (show T-s<(d:ℝ) by linarith [ht.2])
      simpa only [Real.toNNReal_coe] using H'
    exact hPrefix T (by rw [hτ]; exact WithTop.coe_lt_coe.mpr hh) T ⟨ht.1,le_rfl⟩
  exact ⟨hd,Noba2021.Bridges.upperLegOppositeContact Y p hp h0 a s d hd hY.pos
    L R hB hL hR hstart (hdriver d) hpath hopp⟩
