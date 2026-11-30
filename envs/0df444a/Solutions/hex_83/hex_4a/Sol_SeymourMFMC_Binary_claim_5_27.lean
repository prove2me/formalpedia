-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:29:55.022127+00:00
-- url     : https://prove2.me/submissions/1e6dfbc1-f5c4-4723-b4ad-64fa6c35af6d

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit
import Theorems.hex_3d.hex_c3.Thm_SeymourMFMC_Binary_claim_5_18
import Theorems.hex_fb.hex_a8.Thm_SeymourMFMC_Binary_claim_5_23

namespace SeymourMFMC.Binary

/-- An element of `Uⱼ` is forced by every `z ∈ Zⱼ`. -/
private lemma c527_arrow_of_ublock {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    {Zj : Finset α} {v z : α} (hv : v ∈ Ublock L Zj) (hz : z ∈ Zj) : Arrow L z v := by
  have h := (Finset.mem_filter.mp hv).2
  rw [← h] at hz
  exact (Finset.mem_filter.mp hz).2

private lemma c527_ublock_ground {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    {Zj : Finset α} {v : α} (hv : v ∈ Ublock L Zj) :
    v ∈ ground L \ Zj := by
  have h := Finset.mem_filter.mp hv
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h.1).1, fun hz => ?_⟩
  rw [← h.2] at hz
  exact (Finset.mem_sdiff.mp h.1).2 (Finset.mem_filter.mp hz).1

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v v' : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (hv' : v' ∈ Ustar L Zj)
    (hv'u : Imp L Zj v' u) (huv : Imp L Zi u v) :
    (Imp L Zi u v' ∧ Imp L Zj v' u) ∧ (Imp L Zi u v ∧ Imp L Zj v u) := by
  obtain ⟨hgr, htau, hcl, hbin, _, _, _⟩ := claim_5_18 L hL Zj hZj
  have hvU : v ∈ Ublock L Zj := (Finset.mem_filter.mp hv).1
  have hv'U : v' ∈ Ublock L Zj := (Finset.mem_filter.mp hv').1
  have hvinit : IsInitial (contraction L Zj) v := (Finset.mem_filter.mp hv).2
  have h523 := claim_5_23 L hL Zj Zi hZj hZi (Ne.symm hij) v' u hv' hu hv'u
  have h523' := claim_5_23 L hL Zi Zj hZi hZj hij u v hu hv huv
  -- every B ∈ mb(L) containing v' contains v
  have hclaim : ∀ B ∈ mb L, v' ∈ B → v ∈ B := by
    intro B hB hv'B
    by_cases hdj : Disjoint B Zj
    · have huB : u ∈ B := by
        by_contra huB; exact hv'u ⟨B, hB, hv'B, huB, hdj⟩
      have hdi := h523 B hB hv'B hdj
      by_contra hvB; exact huv ⟨B, hB, huB, hvB, hdi⟩
    · obtain ⟨z, hzB, hzZ⟩ := Finset.not_disjoint_iff.mp hdj
      exact (c527_arrow_of_ublock hvU hzZ).2.2.1 B hB hzB
  -- hence v, v' parallel (or equal) in L_j
  have hv'gj : v' ∈ ground (contraction L Zj) := by rw [hgr]; exact c527_ublock_ground hv'U
  have hvgj : v ∈ ground (contraction L Zj) := by rw [hgr]; exact c527_ublock_ground hvU
  have hmbj : ∀ B, B ∈ mb (contraction L Zj) → B ∈ mb L ∧ Disjoint B Zj := by
    intro B hB
    have h1 := mem_mb.mp hB
    have h2 := mem_blocker_contraction.mp h1.1
    exact ⟨mem_mb.mpr ⟨h2.1, by rw [← htau]; exact h1.2⟩, h2.2⟩
  have hpar : v ∈ point (contraction L Zj) v' := by
    by_contra hnp
    apply hvinit.2 v' hv'gj
    refine ⟨hv'gj, hvgj, fun B hB hv'B => hclaim B (hmbj B hB).1 hv'B, hnp⟩
  have hiff := ((mem_point_iff hcl hbin hv'gj).mp hpar).2
  -- membership transfer for B ∈ mb(L) disjoint from Zⱼ
  have htrans : ∀ B ∈ mb L, Disjoint B Zj → (v' ∈ B ↔ v ∈ B) := by
    intro B hB hdj
    have hBj : B ∈ blocker (contraction L Zj) :=
      mem_blocker_contraction.mpr ⟨(mem_mb.mp hB).1, hdj⟩
    exact hiff B hBj
  have hvu : Imp L Zj v u := by
    rintro ⟨B, hB, hvB, huB, hdj⟩
    exact hv'u ⟨B, hB, (htrans B hB hdj).mpr hvB, huB, hdj⟩
  have huv' : Imp L Zi u v' := by
    rintro ⟨B, hB, huB, hv'B, hdi⟩
    have hvB : v ∈ B := by
      by_contra hvB; exact huv ⟨B, hB, huB, hvB, hdi⟩
    have hdj := h523' B hB huB hdi
    exact hv'B ((htrans B hB hdj).mpr hvB)
  exact ⟨⟨huv', hv'u⟩, ⟨huv, hvu⟩⟩

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v v' : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (hv' : v' ∈ Ustar L Zj)
    (hv'u : Imp L Zj v' u) (huv : Imp L Zi u v) :
    (Imp L Zi u v' ∧ Imp L Zj v' u) ∧ (Imp L Zi u v ∧ Imp L Zj v u) := by
  exact SeymourMFMC.Binary.solution_inner L hL Zi Zj hZi hZj hij u v v' hu hv hv' hv'u huv
