-- Prove2me | solution 1 for Noba2021.Bridges.antitoneBarrierThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:08:59.442683+00:00
-- url     : https://prove2.me/submissions/93f73007-fe61-4082-bb3a-1ee64a78736a

import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (β : ℝ) (hβ : 0 < β)
    (hanti : AntitoneOn f (Ioi 0)) (hlim : Tendsto f atTop (𝓝 0)) :
    let S := {b : ℝ | 0 < b ∧ β * f b ≤ 1}
    let a := sInf S
    S.Nonempty ∧ BddBelow S ∧ 0 ≤ a ∧
      (∀ b > 0, b < a → 1 < β * f b) ∧
      (∀ b > a, β * f b ≤ 1) := by
  dsimp only
  let S := {b : ℝ | 0 < b ∧ β * f b ≤ 1}
  change S.Nonempty ∧ BddBelow S ∧ 0 ≤ sInf S ∧
    (∀ b > 0, b < sInf S → 1 < β * f b) ∧
    (∀ b > sInf S, β * f b ≤ 1)
  have he : ∀ᶠ b : ℝ in atTop, f b < 1 / β :=
    hlim.eventually (gt_mem_nhds (one_div_pos.mpr hβ))
  have hp : ∀ᶠ b : ℝ in atTop, 0 < b := eventually_gt_atTop 0
  obtain ⟨b, hb, h⟩ := (hp.and he).exists
  have hn : S.Nonempty :=
    ⟨b, hb, le_of_lt (by simpa [mul_comm] using (lt_div_iff₀ hβ).mp h)⟩
  have hB : BddBelow S := ⟨(0 : ℝ), fun (r : ℝ) (hr : r ∈ S) => (show (0 : ℝ) < r from hr.1).le⟩
  have ha : 0 ≤ sInf S := le_csInf hn (fun (r : ℝ) (hr : r ∈ S) => (show (0 : ℝ) < r from hr.1).le)
  refine ⟨hn,hB,ha,?_,?_⟩
  · intro b hb hba
    by_contra! h
    exact (not_le_of_gt hba) (csInf_le hB (show b ∈ S from ⟨hb,h⟩))
  · intro b hab
    obtain ⟨c,hc,hcb⟩ := exists_lt_of_csInf_lt hn hab
    exact (mul_le_mul_of_nonneg_left (hanti hc.1 (ha.trans_lt hab) hcb.le) hβ.le).trans hc.2
