-- Prove2me | solution 1 for Noba2021.Bridges.upperLegActualPrefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:56:40.174485+00:00
-- url     : https://prove2.me/submissions/87110866-c33f-4778-9b88-1f072e85619b

import Theorems.hex_93.hex_3d.Thm_Noba2021_Bridges_stieltjesRestartCanonical
import Theorems.hex_44.hex_0d.Thm_Noba2021_Bridges_drawdownSilenceLeg
import Theorems.hex_8e.hex_57.Thm_Noba2021_Bridges_oneSidedReflectionPrefix
import Theorems.hex_d3.hex_db.Thm_Noba2021_Bridges_runningOverrunCompensation
import Theorems.hex_91.hex_2d.Thm_Noba2021_Bridges_shiftedRealRunningSup
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s T : ℝ) (hs : 0 ≤ s) (hY : PathHyp Y a) (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hYp : ∀ t, Y (max s t)+(-L s+R s) = a+p (t-s).toNNReal)
    (hT : ((T-s).toNNReal:WithTop ℝ≥0) <
      firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()) :
    ∀ t ∈ Icc s T,
      L t=L s+LevyExtrema.SBA.runSup p (t-s).toNNReal ∧ R t=R s := by
  let y (t : ℝ) := a+p (t-s).toNNReal
  let z (t : ℝ) := p (t-s).toNNReal
  let S := LevyExtrema.SBA.runSup p
  have he : (fun t => y t-a)=z := by funext t; unfold y z; ring
  have H := Noba2021.Bridges.runningSupForCadlag p hp h0
  have hU (t : ℝ) : updL y a (fun _ => 0) t = S (t-s).toNNReal := by
    have hh := Noba2021.Bridges.shiftedRealRunningSup p s t
    obtain ⟨B,hB',h⟩ := Noba2021.Bridges.cadlagCompactBound p hp (t-s).toNNReal
    have hb : BddAbove (z '' Iic t) := by
      change BddAbove ((fun r : ℝ => p (r-s).toNNReal) '' Iic t)
      rw [hh.1]
      exact ⟨B,fun _ ⟨r,hr,e⟩ => e ▸ (le_abs_self _).trans (h r hr.2)⟩
    have h' := Noba2021.Bridges.runningOverrunCompensation z t 0 hb
    change rsup (fun u => max 0 (y u+0-a)) t=_
    simp only [add_zero]
    have he' : (fun u => max 0 (y u-a)) = fun u => max 0 (z u) :=
      funext (fun u => congrArg (max 0) (congrFun he u))
    rw [he']
    rw [show (fun u => max 0 (z u))=(fun u => max 0 (z u-0)) by simp, h',sub_zero]
    rw [show rsup z t=S (t-s).toNNReal from hh.2,max_eq_right (H.2.1 _).2]
  have hs₀ := Noba2021.Bridges.drawdownSilenceLeg p hp h0 a s T hY.pos hT
  have hf (t : ℝ) (ht : t≤T) :
      0 ≤ updL y a (fun _ => 0) t ∧ 0 ≤ y t-updL y a (fun _ => 0) t := by
    rw [hU]
    have h := hs₀ t ht
    change 0 ≤ y t-max 0 (rsup (fun z => y z-a) t) at h
    rw [he,show rsup z t=S (t-s).toNNReal from (Noba2021.Bridges.shiftedRealRunningSup p s t).2,
      max_eq_right (H.2.1 _).2] at h
    exact ⟨(H.2.1 _).2,h⟩
  have hRestart := Noba2021.Bridges.stieltjesRestartCanonical Y s a hs hY L R hB hL hR
  change ∀ t ≥ s, L t-L s=Lst (fun t => Y (max s t)+(-L s+R s)) a t ∧
    R t-R s=Rst (fun t => Y (max s t)+(-L s+R s)) a t at hRestart
  rw [show (fun t => Y (max s t)+(-L s+R s))=y from funext hYp] at hRestart
  intro t ht
  obtain ⟨hl,hr⟩ := (Noba2021.Bridges.oneSidedReflectionPrefix y a T).2 hf t ht.2
  obtain ⟨hLL,hRR⟩ := hRestart t ht.1
  rw [hr] at hRR
  rw [hl,hU] at hLL
  dsimp only [S] at hLL
  exact ⟨by linarith,by linarith⟩
