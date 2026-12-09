-- Prove2me | solution 1 for Noba2021.Bridges.nestedOneSidedLegCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:11:41.879963+00:00
-- url     : https://prove2.me/submissions/c27c9ac0-7dda-44aa-a9e9-414056f06308

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_d3.hex_db.Thm_Noba2021_Bridges_runningOverrunCompensation
import Theorems.hex_8e.hex_57.Thm_Noba2021_Bridges_oneSidedReflectionPrefix
import Mathlib
open Set Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem solution (y : ℝ → ℝ) (a T ε g : ℝ) (hg : 0 ≤ g) (hge : g ≤ ε)
    (hB₁ : ∀ t ≤ T, BddAbove ((fun s => y s-a) '' Iic t))
    (hB₂ : ∀ t ≤ T, BddAbove ((fun s => -y s) '' Iic t)) :
    let z := fun t => y t+g
    let u := fun t => rsup (fun s => y s-a) t
    let r := fun t => rsup (fun s => -y s) t
    ((∀ t ≤ T, y t + max 0 (r t) ≤ a) →
       ∀ t ≤ T, Lst y a t = 0 ∧ Lst z (a+ε) t = 0 ∧
         Rst y a t = max 0 (r t) ∧ Rst z (a+ε) t = max 0 (r t-g)) ∧
    ((∀ t ≤ T, 0 ≤ y t - max 0 (u t)) →
       ∀ t ≤ T, Rst y a t = 0 ∧ Rst z (a+ε) t = 0 ∧
         Lst y a t = max 0 (u t) ∧ Lst z (a+ε) t = max 0 (u t-(ε-g))) := by
  dsimp only
  let z (t : ℝ) := y t+g
  let u (t : ℝ) := rsup (fun s => y s-a) t
  let r (t : ℝ) := rsup (fun s => -y s) t
  have hre (t : ℝ) (ht : t ≤ T) : updR y (fun _ => 0) t = max 0 (r t) := by
    have H := Noba2021.Bridges.runningOverrunCompensation (fun s => -y s) t 0 (hB₂ t ht)
    simpa only [updR,r,zero_sub,sub_zero] using H
  have hrz (t : ℝ) (ht : t ≤ T) : updR z (fun _ => 0) t = max 0 (r t-g) := by
    have H := Noba2021.Bridges.runningOverrunCompensation (fun s => -y s) t g (hB₂ t ht)
    unfold updR z
    convert H using 3 <;> ring
  have hue (t : ℝ) (ht : t ≤ T) : updL y a (fun _ => 0) t = max 0 (u t) := by
    have H := Noba2021.Bridges.runningOverrunCompensation (fun s => y s-a) t 0 (hB₁ t ht)
    simpa only [updL,u,add_zero,sub_zero] using H
  have huz (t : ℝ) (ht : t ≤ T) : updL z (a+ε) (fun _ => 0) t = max 0 (u t-(ε-g)) := by
    have H := Noba2021.Bridges.runningOverrunCompensation (fun s => y s-a) t (ε-g) (hB₁ t ht)
    unfold updL z
    convert H using 3 <;> ring
  refine ⟨?_,?_⟩
  · intro hn t ht
    have hh (s : ℝ) (hs : s ≤ T) : y s + updR y (fun _ => 0) s ≤ a := by
      rw [hre s hs]; exact hn s hs
    have hj (s : ℝ) (hs : s ≤ T) : z s+updR z (fun _ => 0) s ≤ a+ε := by
      rw [hrz s hs]
      have h := max_le_max (show (0:ℝ) ≤ 0 from le_rfl) (sub_le_self (r s) hg)
      dsimp [z]
      linarith [hn s hs]
    obtain ⟨hL,hR⟩ := (Noba2021.Bridges.oneSidedReflectionPrefix y a T).1 hh t ht
    obtain ⟨hzL,hzR⟩ := (Noba2021.Bridges.oneSidedReflectionPrefix z (a+ε) T).1 hj t ht
    exact ⟨hL,hzL,hR.trans (hre t ht),hzR.trans (hrz t ht)⟩
  · intro hn t ht
    have hh (s : ℝ) (hs : s ≤ T) : 0 ≤ updL y a (fun _ => 0) s ∧ 0 ≤ y s-updL y a (fun _ => 0) s := by
      rw [hue s hs]; exact ⟨le_max_left _ _,hn s hs⟩
    have hj (s : ℝ) (hs : s ≤ T) : 0 ≤ updL z (a+ε) (fun _ => 0) s ∧
        0 ≤ z s-updL z (a+ε) (fun _ => 0) s := by
      rw [huz s hs]
      refine ⟨le_max_left _ _,?_⟩
      have h := max_le_max (show (0:ℝ) ≤ 0 from le_rfl) (sub_le_self (u s) (sub_nonneg.mpr hge))
      dsimp [z]
      linarith [hn s hs]
    obtain ⟨hL,hR⟩ := (Noba2021.Bridges.oneSidedReflectionPrefix y a T).2 hh t ht
    obtain ⟨hzL,hzR⟩ := (Noba2021.Bridges.oneSidedReflectionPrefix z (a+ε) T).2 hj t ht
    exact ⟨hR,hzR,hL.trans (hue t ht),hzL.trans (huz t ht)⟩
