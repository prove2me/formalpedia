-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.storage_negative_time_extension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:33:44.861772+00:00
-- url     : https://prove2.me/submissions/0ff04d75-84bd-41e0-afcf-575694b76208

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology ProbabilityTheory Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal Topology

private theorem sup_zero {h : ℝ → ℝ} {t : ℝ} (hz : ∀ s ≤ t, h s = 0) : rsup h t = 0 := by
  have hfun : (fun s : Iic t => h s) = fun _ => (0 : ℝ) := funext fun s => hz s s.2
  letI : Nonempty (Iic t) := ⟨⟨t, mem_Iic.2 le_rfl⟩⟩
  unfold rsup
  rw [hfun, ciSup_const]

private theorem iter_zero_of_initial_band (y : ℝ → ℝ) (c : ℝ)
    (hy : ∀ s ≤ 0, 0 ≤ y s ∧ y s ≤ c) (n : ℕ) :
    ∀ t ≤ 0, (iter y c n).1 t = 0 ∧ (iter y c n).2 t = 0 := by
  have hU (R : ℝ → ℝ) (hR : ∀ s ≤ 0, R s = 0) (t : ℝ) (ht : t ≤ 0) :
      updL y c R t = 0 := by
    exact sup_zero fun s hs => by
      rw [hR s (hs.trans ht)]
      exact max_eq_left (by linarith [(hy s (hs.trans ht)).2])
  have hL (L : ℝ → ℝ) (hL : ∀ s ≤ 0, L s = 0) (t : ℝ) (ht : t ≤ 0) :
      updR y L t = 0 := by
    exact sup_zero fun s hs => by
      rw [hL s (hs.trans ht)]
      exact max_eq_left (by linarith [(hy s (hs.trans ht)).1])
  induction n with
  | zero => intro t ht; exact ⟨rfl, hL _ (fun _ _ => rfl) t ht⟩
  | succ n ih =>
    intro t ht
    have hu : ∀ s ≤ 0, updL y c (iter y c n).2 s = 0 :=
      fun s hs => hU _ (fun z hz => (ih z hz).2) s hs
    exact ⟨hu t ht, hL _ hu t ht⟩

theorem solution (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (hzero : X 0 = 0)
    (x c : ℝ) (hx : 0 ≤ x) (hxc : x ≤ c) (hc : 0 < c) :
    let y := fun t : ℝ => x - X t.toNNReal
    PathHyp y c ∧ (∀ t ≤ 0, Lst y c t = 0 ∧ Rst y c t = 0) := by
  intro y
  have yneg (t : ℝ) (ht : t ≤ 0) : y t = x := by
    simp [y, Real.toNNReal_of_nonpos ht, hzero]
  have hy0 (t : ℝ) (ht : t ≤ 0) : 0 ≤ y t ∧ y t ≤ c := yneg t ht ▸ ⟨hx, hxc⟩
  refine ⟨⟨hc, ?_, ?_, fun t ht => hy0 t ht.le⟩, ?_⟩
  · intro t
    exact continuousWithinAt_const.sub ((hX t.toNNReal).1.comp
      continuous_real_toNNReal.continuousWithinAt (fun _ hs => Real.toNNReal_mono hs))
  · intro t
    rcases le_or_gt t 0 with ht | ht
    · refine ⟨x, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (yneg s (hs.le.trans ht)).symm
    · obtain ⟨l, hl⟩ := (hX t.toNNReal).2
      have htime : Tendsto Real.toNNReal (𝓝[<] t) (𝓝[<] t.toNNReal) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨continuous_real_toNNReal.continuousAt.continuousWithinAt, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (Real.toNNReal_lt_toNNReal_iff ht).mpr hs
      exact ⟨x - l, tendsto_const_nhds.sub (hl.comp htime)⟩
  · intro t ht
    constructor
    · simp [Lst, fun n => (iter_zero_of_initial_band y c hy0 n t ht).1]
    · simp [Rst, fun n => (iter_zero_of_initial_band y c hy0 n t ht).2]
