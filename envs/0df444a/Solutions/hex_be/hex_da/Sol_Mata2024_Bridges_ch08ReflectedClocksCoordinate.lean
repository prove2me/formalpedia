-- Prove2me | solution 1 for Mata2024.Bridges.ch08ReflectedClocksCoordinate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:47:42.579187+00:00
-- url     : https://prove2.me/submissions/01d00408-7908-46f2-afb6-f1a892344336

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_32.hex_08.Thm_Mata2024_Bridges_rawStrictBelowIgnoresTimeZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} (X : ℝ≥0→Ω→ℝ) (b x : ℝ) (hx : x∈Icc 0 b)
    (h0 : ∀ ω,X 0 ω=0) :
    let U (Y : ℝ≥0→Ω→ℝ) (t : ℝ≥0) (ω : Ω) :=
      b-(max (b-x) (LevyExtrema.SBA.runSup (fun s => Y s ω) t)-Y t ω)
    let NX (t : ℝ≥0) (ω : Ω) := -X t ω
    (∀ t ω,U X t ω=b-reflectAtSup X (b-x) t ω) ∧
    (∀ t ω,U NX t ω=b-reflectAtInf X (b-x) t ω) ∧
    strictBelow (U X) 0=reflectedSupExit X (b-x) b ∧
    strictBelow (U NX) 0=reflectedInfExit X (b-x) b := by
  dsimp only
  let U (Y : ℝ≥0→Ω→ℝ) (t : ℝ≥0) (ω : Ω) :=
    b-(max (b-x) (LevyExtrema.SBA.runSup (fun s => Y s ω) t)-Y t ω)
  let NX (t : ℝ≥0) (ω : Ω) := -X t ω
  have E (p : ℝ≥0→Ω→ℝ) (t : ℝ≥0) (ω : Ω) :
      LevyExtrema.SBA.runSup (fun u => p u ω) t=runningSup p t ω := by
    unfold LevyExtrema.SBA.runSup runningSup
    congr 1
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s,hs.2,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s,⟨bot_le,hs⟩,rfl⟩
  have H (t : ℝ≥0) (ω : Ω) : runningSup NX t ω = -runningInf X t ω := by
    unfold runningSup runningInf
    rw [← Real.sSup_neg]
    congr 1
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s,hs,neg_neg _⟩
    · rintro ⟨s,hs,he⟩
      exact ⟨s,hs,by dsimp [NX]; linarith⟩
  have eU (t : ℝ≥0) (ω : Ω) : U X t ω=b-reflectAtSup X (b-x) t ω := by
    unfold U reflectAtSup
    rw [E]
  have eI (t : ℝ≥0) (ω : Ω) : U NX t ω=b-reflectAtInf X (b-x) t ω := by
    unfold U reflectAtInf
    rw [E,H]
    dsimp [NX]
    rcases le_total (b-x) (-runningInf X t ω) with hl|hr
    · rw [max_eq_right hl,min_eq_left (by linarith)]
      ring
    · rw [max_eq_left hr,min_eq_right (by linarith)]
      ring
  have T (Y : ℝ≥0→Ω→ℝ) (hY : ∀ ω,Y 0 ω=0) (R : ℝ≥0→Ω→ℝ) (he : ∀ t ω,U Y t ω=b-R t ω) :
      strictBelow (U Y) 0=tauPlus R b := by
    funext ω
    have H0 : 0 ≤ U Y 0 ω := by
      simp only [U,LevyExtrema.SBA.runSup,Icc_self,image_singleton,csSup_singleton,hY ω,sub_zero,max_eq_left (sub_nonneg.mpr hx.2)]
      linarith [hx.1]
    have HR := Mata2024.Bridges.rawStrictBelowIgnoresTimeZero (U Y) ω 0 0
      (by simpa only [zero_add] using H0)
    simp only [zero_add] at HR
    rw [HR]
    unfold Mata2024.firstBelow tauPlus
    congr 1
    ext t
    constructor
    · rintro ⟨s,hs,hy,rfl⟩
      exact ⟨s,hs,rfl,by change U Y s ω<0 at hy; rw [he s ω] at hy; linarith⟩
    · rintro ⟨s,hs,rfl,hy⟩
      refine ⟨s,hs,?_,rfl⟩
      change U Y s ω<0
      rw [he s ω]
      linarith
  exact ⟨eU,eI,T X h0 _ eU,T NX (fun ω => by simp [NX,h0]) _ eI⟩
