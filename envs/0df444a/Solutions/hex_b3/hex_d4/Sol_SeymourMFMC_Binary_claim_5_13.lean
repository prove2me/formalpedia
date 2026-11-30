-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:29:10.572337+00:00
-- url     : https://prove2.me/submissions/a2e856f5-6d1d-412f-97af-1eac51e6d92f

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

private def c513_w {α : Type*} [DecidableEq α] (a b : α) (u : α) : ℕ :=
  if u = a then 2 else if u = b then 0 else 1

private lemma c513_wsum {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (B : Finset α) :
    ∑ u ∈ B, c513_w a b u + (if b ∈ B then 1 else 0) = B.card + (if a ∈ B then 1 else 0) := by
  have h1 : ∑ u ∈ B, (c513_w a b u + (if u = b then 1 else 0)) =
      ∑ u ∈ B, (1 + (if u = a then 1 else 0)) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold c513_w
    by_cases hua : u = a
    · subst hua; simp [hab]
    · by_cases hub : u = b
      · subst hub; simp [hua]
      · simp [hua, hub]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
  simpa [Finset.sum_ite_eq'] using h1

private lemma c513_core {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (a b : α) (hab : Arrow L a b) (hba : Arrow L b a)
    (hcard : (point L b).card ≤ (point L a).card) :
    ∀ B ∈ blocker L, (B \ {a, b}).card % 2 = tau L % 2 := by
  have hcl := hL.clutter
  have hbin := hL.binary
  have haG : a ∈ ground L := hab.1
  have hbG : b ∈ ground L := hab.2.1
  have hne : a ≠ b := fun h => by subst h; exact hab.2.2.2 (mem_point_self L a)
  have hbPa : b ∉ point L a := hab.2.2.2
  have haPb : a ∉ point L b := hba.2.2.2
  have hbl := blocker_nonempty hcl hL.ne_single
  set w := c513_w a b with hw
  -- lower bound
  have hlow : ∀ B ∈ blocker L, tau L ≤ ∑ u ∈ B, w u := by
    intro B hB
    have hs := c513_wsum hne B
    have ht := tau_le_card hB
    by_cases hbB : b ∈ B
    · by_cases haB : a ∈ B
      · simp only [hbB, haB, if_true] at hs; rw [hw]; omega
      · by_cases hc : B.card = tau L
        · exact absurd (hba.2.2.1 B (mem_mb.mpr ⟨hB, hc⟩) hbB) haB
        · simp only [hbB, haB, if_true, if_false] at hs; rw [hw]; omega
    · simp only [hbB, if_false] at hs
      split_ifs at hs <;> rw [hw] <;> omega
  have hmbw : ∀ B ∈ mb L, ∑ u ∈ B, w u = tau L := by
    intro B hB
    obtain ⟨hB1, hB2⟩ := mem_mb.mp hB
    have hs := c513_wsum hne B
    by_cases haB : a ∈ B
    · have hbB := hab.2.2.1 B hB haB
      simp only [hbB, haB, if_true] at hs; rw [hw]; omega
    · have hbB : b ∉ B := fun h => haB (hba.2.2.1 B hB h)
      simp only [hbB, haB, if_false] at hs; rw [hw]; omega
  have htau : tauW L w = tau L := by
    obtain ⟨B0, hB0, hB0w⟩ := exists_tauW w hbl
    obtain ⟨B1, hB1, -⟩ := exists_mem_mb hbl
    have h1 := hlow B0 hB0
    have h2 := tauW_le w (mem_mb.mp hB1).1
    rw [hmbw B1 hB1] at h2
    omega
  have hcrit : CritW L w := by
    intro u hu _
    obtain ⟨B, hB, huB⟩ := exists_mb_of_critical hL.critical hu
    exact ⟨B, (mem_mb.mp hB).1, huB, by rw [hmbw B hB, htau]⟩
  have hsumG : ∑ u ∈ ground L, w u = (ground L).card := by
    have hs := c513_wsum hne (ground L)
    simp only [haG, hbG, if_true] at hs
    rw [hw]; omega
  -- m-computation
  set s : α → ℕ := fun u => ∑ v ∈ point L u, w v with hs_def
  have hfact : ∀ u ∈ ground L,
      s u + (if u ∈ point L b then 1 else 0) =
        (point L u).card + (if u ∈ point L a then 1 else 0) := by
    intro u hu
    have hs := c513_wsum hne (point L u)
    have e1 : (b ∈ point L u) ↔ (u ∈ point L b) :=
      ⟨fun h => mem_point_comm hcl hbin hu h, fun h => mem_point_comm hcl hbin hbG h⟩
    have e2 : (a ∈ point L u) ↔ (u ∈ point L a) :=
      ⟨fun h => mem_point_comm hcl hbin hu h, fun h => mem_point_comm hcl hbin haG h⟩
    rw [← hw] at hs
    simp only [hs_def]
    by_cases h1 : u ∈ point L b <;> by_cases h2 : u ∈ point L a <;>
      simp only [h1, h2, e1, e2, if_true, if_false] at hs ⊢ <;> omega
  have hsumS : ∑ u ∈ ground L, s u + (point L b).card = msum L + (point L a).card := by
    have h := Finset.sum_congr rfl hfact
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    have hPa : ∑ u ∈ ground L, (if u ∈ point L a then 1 else 0) = (point L a).card := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (point_subset_ground haG)]
      simp
    have hPb : ∑ u ∈ ground L, (if u ∈ point L b then 1 else 0) = (point L b).card := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (point_subset_ground hbG)]
      simp
    rw [hPa, hPb] at h
    unfold msum
    exact h
  have hmW : mW L w + s b = ∑ u ∈ ground L, s u + s a := by
    have h1 : ∑ u ∈ ground L, (w u * s u + (if u = b then s u else 0)) =
        ∑ u ∈ ground L, (s u + (if u = a then s u else 0)) := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [hw]; unfold c513_w
      by_cases hua : u = a
      · subst hua; simp [hne]; ring
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at h1
    simp only [haG, hbG, if_true] at h1
    unfold mW
    exact h1
  have hsa := hfact a haG
  have hsb := hfact b hbG
  simp only [haPb, hbPa, mem_point_self, if_true, if_false] at hsa hsb
  have hm : msum L < mW L w := by omega
  have hp := hL.m_max w htau hcrit hsumG hm
  have hpar := parity_of_packsW hbin hp hcrit
  intro B hB
  have h := hpar B hB
  rw [htau] at h
  have hfeq : B.filter (fun u => Odd (w u)) = B \ {a, b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rw [hw]; unfold c513_w
    by_cases hua : u = a
    · subst hua; simp
    · by_cases hub : u = b
      · subst hub; simp [hua]
      · simp [hua, hub]
  rw [hfeq] at h
  exact h

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (y z : α) (hy : y ∈ Zset L) (hz : z ∈ Zset L) (hyz : Arrow L y z) :
    ∀ B ∈ blocker L, (B \ {y, z}).card % 2 = tau L % 2 := by
  have hzy : Arrow L z y := (Finset.mem_filter.mp hz).2 y hyz.1 hyz
  rcases le_total (point L z).card (point L y).card with h | h
  · exact c513_core L hL y z hyz hzy h
  · intro B hB
    rw [Finset.pair_comm]
    exact c513_core L hL z y hzy hyz h B hB

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (y z : α) (hy : y ∈ Zset L) (hz : z ∈ Zset L) (hyz : Arrow L y z) :
    ∀ B ∈ blocker L, (B \ {y, z}).card % 2 = tau L % 2 := by
  exact SeymourMFMC.Binary.solution_inner L hL y z hy hz hyz
