-- Prove2me | solution 1 for Noba2021.Bridges.nestedBandRegulatorIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:25:28.120411+00:00
-- url     : https://prove2.me/submissions/1987fbe6-d6f5-4e83-a7a1-b891d4ff0e53

import Theorems.hex_e4.hex_a3.Thm_Noba2021_Bridges_restartReflectedPath
import Theorems.hex_e1.hex_64.Thm_Noba2021_Bridges_restartDriverPath
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_1a.hex_d8.Thm_Noba2021_Bridges_largerBandRegulatorBound
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (a b : ℝ) (hb : 0 < b)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYl : ∀ t, ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l))
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (h1 : ∀ t, Y t-L₁ t+R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Y t-L₂ t+R₂ t ∈ Icc 0 b)
    (hUs : L₁.measure {t | Y t-L₁ t+R₁ t < a} = 0)
    (hUq : L₂.measure {t | Y t-L₂ t+R₂ t < b} = 0)
    (hLs : R₁.measure {t | 0 < Y t-L₁ t+R₁ t} = 0)
    (hLq : R₂.measure {t | 0 < Y t-L₂ t+R₂ t} = 0)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hgap : (Y s-L₂ s+R₂ s)-(Y s-L₁ s+R₁ s) ∈ Icc 0 (b-a)) :
    L₂ t-L₂ s ≤ L₁ t-L₁ s ∧ R₂ t-R₂ s ≤ R₁ t-R₁ s := by
  let z (u : ℝ) := Y (max s u) + (-L₁ s+R₁ s)
  let y (u : ℝ) := Y (max s u) + (-L₂ s+R₂ s)
  obtain ⟨A₁,B₁,hn₁,hp₁,hb₁,hUA₁,hUB₁⟩ :=
    Noba2021.Bridges.restartReflectedPath Y s a L₁ R₁ h1 hUs hLs
  obtain ⟨A₂,B₂,hn₂,hp₂,hb₂,hUA₂,hUB₂⟩ :=
    Noba2021.Bridges.restartReflectedPath Y s b L₂ R₂ h2 hUq hLq
  have hc : Y s+(-L₂ s+R₂ s) ∈ Icc 0 b := by convert h2 s using 1 <;> ring
  have hy : PathHyp y b :=
    Noba2021.Bridges.restartDriverPath Y s (-L₂ s+R₂ s) b hs hb hc hY hYl
  have hA₂ (t : ℝ) (ht : t < 0) : A₂ t = 0 := (hn₂ t (ht.le.trans hs)).1
  have hB₂ (t : ℝ) (ht : t < 0) : B₂ t = 0 := (hn₂ t (ht.le.trans hs)).2
  obtain ⟨hL,hR⟩ := Noba2021.Bridges.largerBandCanonicalMatch y b hy A₂ B₂ hA₂ hB₂
    hb₂ hUA₂ hUB₂
  have horder (u : ℝ) : z u ≤ y u ∧ y u-b ≤ z u-a := by
    dsimp [y,z]
    exact ⟨by linarith [hgap.1],by linarith [hgap.2]⟩
  have hnon (u : ℝ) : 0 ≤ A₁ u ∧ 0 ≤ B₁ u := by
    rcases le_or_gt u s with hu | hu
    · simp [(hn₁ u hu).1,(hn₁ u hu).2]
    · exact ⟨(hn₁ s le_rfl).1 ▸ A₁.mono hu.le,(hn₁ s le_rfl).2 ▸ B₁.mono hu.le⟩
  have hb' := Noba2021.Bridges.largerBandRegulatorBound y z A₁ B₁ a b horder
    A₁.mono B₁.mono (fun u => (hnon u).1) (fun u => (hnon u).2) hb₁ t
  rw [← hL,← hR,(hp₂ t hst).1,(hp₂ t hst).2,(hp₁ t hst).1,(hp₁ t hst).2] at hb'
  exact hb'
