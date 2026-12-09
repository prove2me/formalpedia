-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesRestartCanonical
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:33:23.241765+00:00
-- url     : https://prove2.me/submissions/862fe27f-aeab-40ca-8194-af028eca4f57

import Theorems.hex_e1.hex_64.Thm_Noba2021_Bridges_restartDriverPath
import Theorems.hex_e4.hex_a3.Thm_Noba2021_Bridges_restartReflectedPath
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (s b : ℝ) (hs : 0 ≤ s) (hY : PathHyp Y b)
    (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 b)
    (hL : L.measure {t | Y t-L t+R t < b} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0) :
    let Z (t : ℝ) := Y (max s t)+(-L s+R s)
    ∀ t ≥ s, L t-L s = Lst Z b t ∧ R t-R s = Rst Z b t := by
  let Z (t : ℝ) := Y (max s t)+(-L s+R s)
  have h0 : Y s+(-L s+R s) ∈ Icc 0 b := by
    rw [show Y s+(-L s+R s)=Y s-L s+R s by ring]
    exact hB s
  have hZ : PathHyp Z b :=
    Noba2021.Bridges.restartDriverPath Y s (-L s+R s) b hs hY.pos h0 hY.rc hY.ll
  obtain ⟨U,V,h₀,h₁,hb,hl,hr⟩ :=
    Noba2021.Bridges.restartReflectedPath Y s b L R hB hL hR
  obtain ⟨hU,hV⟩ := Noba2021.Bridges.largerBandCanonicalMatch Z b hZ U V
    (fun t ht => (h₀ t (ht.le.trans hs)).1)
    (fun t ht => (h₀ t (ht.le.trans hs)).2) hb hl hr
  change ∀ t ≥ s, L t-L s = Lst Z b t ∧ R t-R s = Rst Z b t
  intro t ht
  exact ⟨(h₁ t ht).1.symm.trans (congrFun hU t),(h₁ t ht).2.symm.trans (congrFun hV t)⟩
