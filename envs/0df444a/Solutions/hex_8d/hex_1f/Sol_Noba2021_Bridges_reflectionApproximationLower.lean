-- Prove2me | solution 1 for Noba2021.Bridges.reflectionApproximationLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:59.22735+00:00
-- url     : https://prove2.me/submissions/c844b3d9-10b3-479b-beb7-910e96faeb21

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (y : ℝ → ℝ) (a T : ℝ)
    (as bs ys : ℕ → ℝ → ℝ)
    (hn : ∀ k t, 0 ≤ as k t ∧ 0 ≤ bs k t)
    (hy : ∀ t ≤ T, Tendsto (fun k => ys k t) atTop (𝓝 (y t)))
    (ha : ∀ k (s t : ℝ), s ≤ t → t ≤ T → ys k s + bs k s - a ≤ as k t)
    (hb : ∀ k (s t : ℝ), s ≤ t → t ≤ T → as k s - ys k s ≤ bs k t) :
    ENNReal.ofReal (Lst y a T) ≤ liminf (fun k => ENNReal.ofReal (as k T)) atTop ∧
      ENNReal.ofReal (Rst y a T) ≤ liminf (fun k => ENNReal.ofReal (bs k T)) atTop := by
  have sup_step (f : ℝ → ℝ) (t r : ℝ) (hr : r < rsup f t) :
      ∃ s ≤ t, r < f s := by
    have hu : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
    by_contra! h
    exact hr.not_ge (ciSup_le (fun s : Iic t => h s s.2))
  have hl (n : ℕ) (t : ℝ) (ht : t ≤ T) :
      (∀ r < (iter y a n).1 t, ∀ᶠ k in atTop, r < as k t) ∧
      (∀ r < (iter y a n).2 t, ∀ᶠ k in atTop, r < bs k t) := by
    induction n generalizing t with
    | zero =>
      constructor
      · intro r hr
        exact Eventually.of_forall (fun k => hr.trans_le (hn k t).1)
      · intro r hr
        change r < rsup (fun s => max 0 (0-y s)) t at hr
        obtain ⟨s,hst,hrs⟩ := sup_step _ t r hr
        rcases lt_or_ge r 0 with hz | hz
        · exact Eventually.of_forall (fun k => hz.trans_le (hn k t).2)
        · have hs : r < -y s := by linarith [(lt_max_iff.mp hrs).resolve_left hz.not_gt]
          have hc : ∀ᶠ k in atTop, r < -ys k s := (hy s (hst.trans ht)).neg.eventually (lt_mem_nhds hs)
          filter_upwards [hc] with k hk
          linarith [hb k s t hst ht,(hn k s).1]
    | succ n ih =>
      have hA (t : ℝ) (ht : t ≤ T) (r : ℝ) (hr : r < (iter y a (n+1)).1 t) :
          ∀ᶠ k in atTop, r < as k t := by
        change r < rsup (fun s => max 0 (y s+(iter y a n).2 s-a)) t at hr
        obtain ⟨s,hst,hrs⟩ := sup_step _ t r hr
        rcases lt_or_ge r 0 with hz | hz
        · exact Eventually.of_forall (fun k => hz.trans_le (hn k t).1)
        · have hpos := (lt_max_iff.mp hrs).resolve_left hz.not_gt
          let d := (y s+(iter y a n).2 s-a-r)/2
          have hd : 0 < d := by dsimp [d]; linarith
          have h1 : ∀ᶠ k in atTop, y s-d < ys k s :=
            (hy s (hst.trans ht)).eventually (lt_mem_nhds (by linarith))
          have h2 := (ih s (hst.trans ht)).2 ((iter y a n).2 s-d) (by linarith)
          filter_upwards [h1,h2] with k hk1 hk2
          linarith [ha k s t hst ht,show 2*d = y s+(iter y a n).2 s-a-r by dsimp [d]; ring]
      refine ⟨hA t ht,?_⟩
      intro r hr
      change r < rsup (fun s => max 0 ((iter y a (n+1)).1 s-y s)) t at hr
      obtain ⟨s,hst,hrs⟩ := sup_step _ t r hr
      rcases lt_or_ge r 0 with hz | hz
      · exact Eventually.of_forall (fun k => hz.trans_le (hn k t).2)
      · have hp := (lt_max_iff.mp hrs).resolve_left hz.not_gt
        let d := ((iter y a (n+1)).1 s-y s-r)/2
        have hd : 0 < d := by dsimp [d]; linarith
        have h1 : ∀ᶠ k in atTop, ys k s < y s+d :=
          (hy s (hst.trans ht)).eventually (gt_mem_nhds (by linarith))
        have h2 := hA s (hst.trans ht) ((iter y a (n+1)).1 s-d) (by linarith)
        filter_upwards [h1,h2] with k hk1 hk2
        linarith [hb k s t hst ht,show 2*d = (iter y a (n+1)).1 s-y s-r by dsimp [d]; ring]
  have hLim (f g : ℕ → ℝ) (H : ∀ n, ∀ r < f n, ∀ᶠ k in atTop, r < g k) :
      ENNReal.ofReal (⨆ n, f n) ≤ liminf (fun k => ENNReal.ofReal (g k)) atTop := by
    by_contra! hh
    have hf : liminf (fun k => ENNReal.ofReal (g k)) atTop < ⊤ :=
      hh.trans ENNReal.ofReal_lt_top
    let d := (liminf (fun k => ENNReal.ofReal (g k)) atTop).toReal
    have he : ENNReal.ofReal d = liminf (fun k => ENNReal.ofReal (g k)) atTop :=
      ENNReal.ofReal_toReal hf.ne
    have hlt : d < ⨆ n, f n := by
      rw [← he] at hh
      exact lt_of_not_ge (fun h => hh.not_ge (ENNReal.ofReal_le_ofReal h))
    obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup hlt
    obtain ⟨r,hdr,hrn⟩ := exists_between hn
    have hh' : ENNReal.ofReal r ≤ liminf (fun k => ENNReal.ofReal (g k)) atTop :=
      le_liminf_of_le (h := (H n r hrn).mono (fun k hk => ENNReal.ofReal_le_ofReal hk.le))
    rw [← he] at hh'
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hdr)).mpr hdr |>.not_ge hh'
  exact ⟨hLim _ _ (fun n => (hl n T le_rfl).1),hLim _ _ (fun n => (hl n T le_rfl).2)⟩
