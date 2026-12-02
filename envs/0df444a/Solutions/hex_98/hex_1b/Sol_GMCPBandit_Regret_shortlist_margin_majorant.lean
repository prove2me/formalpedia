-- Prove2me | solution 1 for GMCPBandit.Regret.shortlist_margin_majorant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:18:41.251816+00:00
-- url     : https://prove2.me/submissions/03aa0180-f46f-4cfc-b0d7-d6eaee99b8e1

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {K : ℕ} [NeZero K] (tb : ArgmaxRule K) (htb : IsArgmaxRule tb)
    (m r w e : Fin K → ℝ) (h : ℝ) (Ko Ks : Finset (Fin K)) (hpart : ∀ k, k ∈ Ko ∨ k ∈ Ks)
    (hKs : ∀ k ∈ Ks, ∃ j, m k + h < m j) (hr : ∀ k, |r k - m k| ≤ h / 4)
    (hw : ∀ k ∈ Ko, |w k - m k| ≤ e k) :
    (⨆ k, m k) - m (tb w (Finset.univ.filter (fun i => (⨆ j, r j) - h / 2 ≤ r i))) ≤
      ∑ i ∈ Ko, ∑ j ∈ Ko, (m i - m j) *
        (if 0 < m i - m j ∧ m i - m j ≤ e i + e j then 1 else 0) := by
  classical
  set SL := Finset.univ.filter (fun i => (⨆ j, r j) - h / 2 ≤ r i) with hSL
  set π := tb w SL with hπ
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  have hsup : (⨆ k, m k) = m i0 :=
    le_antisymm (ciSup_le fun k => hi0 k (Finset.mem_univ _)) (le_ciSup (Finite.bddAbove_range m) i0)
  have hrsup : ∀ j, r j ≤ ⨆ j, r j := fun j => le_ciSup (Finite.bddAbove_range r) j
  have hr' : ∀ k, r k ≤ m k + h / 4 ∧ m k - h / 4 ≤ r k := fun k => by
    have := abs_le.mp (hr k); constructor <;> linarith
  -- i0 is in the shortlist
  have hi0SL : i0 ∈ SL := by
    simp only [hSL, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (⨆ j, r j) ≤ r i0 + h / 2 := by
      refine ciSup_le fun j => ?_
      have := hi0 j (Finset.mem_univ _)
      have := hr' j; have := hr' i0
      linarith
    linarith
  have hSLne : SL.Nonempty := ⟨i0, hi0SL⟩
  obtain ⟨hpiSL, hπmax⟩ := htb.1 w SL hSLne
  -- no element of Ks is in the shortlist
  have hnotKs : ∀ k ∈ SL, k ∉ Ks := by
    intro k hk hkKs
    obtain ⟨j, hj⟩ := hKs k hkKs
    simp only [hSL, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have := hrsup j; have := hr' j; have := hr' k
    linarith
  have hπKo : π ∈ Ko := (hpart π).resolve_right (hnotKs π hpiSL)
  have hi0Ko : i0 ∈ Ko := (hpart i0).resolve_right (hnotKs i0 hi0SL)
  have hwle : w i0 ≤ w π := hπmax i0 hi0SL
  have hΔ : m i0 - m π ≤ e i0 + e π := by
    have h1 := abs_le.mp (hw i0 hi0Ko)
    have h2 := abs_le.mp (hw π hπKo)
    linarith [h1.1, h2.2]
  have hnn : ∀ i j, 0 ≤ (m i - m j) * (if 0 < m i - m j ∧ m i - m j ≤ e i + e j then 1 else 0) := by
    intro i j
    split_ifs with hij
    · rw [mul_one]; exact hij.1.le
    · rw [mul_zero]
  rw [hsup]
  by_cases hpos : 0 < m i0 - m π
  · have hterm : (m i0 - m π) * (if 0 < m i0 - m π ∧ m i0 - m π ≤ e i0 + e π then 1 else 0) =
        m i0 - m π := by rw [if_pos ⟨hpos, hΔ⟩, mul_one]
    calc m i0 - m π = (m i0 - m π) *
          (if 0 < m i0 - m π ∧ m i0 - m π ≤ e i0 + e π then 1 else 0) := hterm.symm
      _ ≤ ∑ j ∈ Ko, (m i0 - m j) * (if 0 < m i0 - m j ∧ m i0 - m j ≤ e i0 + e j then 1 else 0) :=
          Finset.single_le_sum (f := fun j => (m i0 - m j) *
            (if 0 < m i0 - m j ∧ m i0 - m j ≤ e i0 + e j then 1 else 0))
            (fun j _ => hnn i0 j) hπKo
      _ ≤ ∑ i ∈ Ko, ∑ j ∈ Ko, (m i - m j) *
            (if 0 < m i - m j ∧ m i - m j ≤ e i + e j then 1 else 0) :=
          Finset.single_le_sum (f := fun i => ∑ j ∈ Ko, (m i - m j) *
            (if 0 < m i - m j ∧ m i - m j ≤ e i + e j then 1 else 0))
            (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) hi0Ko
  · push Not at hpos
    exact hpos.trans (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j)

