-- Prove2me | solution 1 for Noba2021.Bridges.runningSupUnchangedAtDrawdown
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:45:47.26054+00:00
-- url     : https://prove2.me/submissions/94ec94b0-dedf-4085-89bc-2269b4c8aa70

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (t : ℝ≥0) (ht : 0 < t)
    (hr : p t < LevyExtrema.SBA.runSup p t) :
    leftLim (LevyExtrema.SBA.runSup p) t = LevyExtrema.SBA.runSup p t := by
  let S := LevyExtrema.SBA.runSup p
  have H := Noba2021.Bridges.runningSupForCadlag p hp h0
  have hM : Monotone S := H.1
  letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  rw [hM.leftLim_eq_sSup]
  have hms : BddAbove (S '' Iio t) := ⟨S t,fun _ ⟨u,hu,he⟩ => he ▸ hM hu.le⟩
  refine le_antisymm (csSup_le ⟨S 0,⟨0,ht,rfl⟩⟩ (fun _ ⟨u,hu,he⟩ => he ▸ hM hu.le)) ?_
  by_contra! h
  have h' : max (sSup (S '' Iio t)) (p t) < S t := max_lt h hr
  change max (sSup (S '' Iio t)) (p t) < sSup (p '' Icc 0 t) at h'
  obtain ⟨B,hB,hb⟩ := Noba2021.Bridges.cadlagCompactBound p hp t
  have hBound : BddAbove (p '' Icc 0 t) :=
    ⟨B,fun _ ⟨u,hu,he⟩ => he ▸ (le_abs_self _).trans (hb u hu.2)⟩
  obtain ⟨v,hv,hlt⟩ := exists_lt_of_lt_csSup (s:=p '' Icc 0 t) ⟨p 0,⟨0,⟨zero_le,zero_le⟩,rfl⟩⟩ h'
  obtain ⟨u,hu,rfl⟩ := hv
  have hut : u < t := lt_of_le_of_ne hu.2 (fun he => (lt_of_le_of_lt (le_max_right _ _) hlt).ne (by rw [he]))
  exact (not_lt_of_ge ((H.2.1 u).1.trans (le_csSup hms ⟨u,hut,rfl⟩)))
    ((le_max_left _ _).trans_lt hlt)
