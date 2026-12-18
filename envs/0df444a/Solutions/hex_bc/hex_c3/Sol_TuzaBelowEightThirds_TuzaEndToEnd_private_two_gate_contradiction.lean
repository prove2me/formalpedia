-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.private_two_gate_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:06.76178+00:00
-- url     : https://prove2.me/submissions/8dea0eec-4d69-4921-be9d-750a4c8e6200

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q q' J₂ : Finset V} {a b c z t x : V}
    (hqQ : q ∈ lt.Q) (hq'Q : q' ∈ lt.Q) (hqq' : q ≠ q')
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haz : a ≠ z) (hbz : b ≠ z)
    (hat : a ≠ t) (hzt : z ≠ t)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxz : x ≠ z) (hxt : x ≠ t)
    (hq_gates : sourceGates lt.O q = {s(a, z), s(b, z)})
    (hq'_base : sourceBaseSet lt.O q' = {s(a, c)})
    (hq'_gates : sourceGates lt.O q' = {s(a, t), s(c, t)})
    (hJ2 : IsCheckTri lt J₂) (hJ2_eq : J₂ = {a, z, t})
    (hred_zt : isRed lt.O s(z, t)) (hzt_unocc : s(z, t) ∉ packEdges lt.K)
    (hchk_bzx : IsCheckTri lt {b, z, x})
    (hred_zx : isRed lt.O s(z, x)) (hzx_unocc : s(z, x) ∉ packEdges lt.K)
    (hFp' : IsFreePage lt q' {a, c, x})
    (hax_f : s(a, x) ∈ packEdges lt.O \ packEdges lt.K)
    (hbx_f : s(b, x) ∈ packEdges lt.O \ packEdges lt.K)
    (hcx_f : s(c, x) ∈ packEdges lt.O \ packEdges lt.K) : False := by
  let T₁ : Finset V := {a, z, t}
  let T₂ : Finset V := {b, z, x}
  let T₃ : Finset V := {a, c, x}
  have hT1_H : lt.H.IsNClique 3 T₁ := by dsimp only [T₁]; rw [← hJ2_eq]; exact hJ2.1
  have hT2_H : lt.H.IsNClique 3 T₂ := hchk_bzx.1
  have hT3_H : lt.H.IsNClique 3 T₃ := hFp'.2.1
  have hT1_red : redCount lt.O T₁ = 1 := by dsimp only [T₁]; rw [← hJ2_eq]; exact hJ2.2.1
  have hT2_red : redCount lt.O T₂ = 1 := hchk_bzx.2.1
  have hT3_red : redCount lt.O T₃ = 1 := hFp'.redCount_eq_one
  have hT1_E : triEdges T₁ = {s(a, z), s(a, t), s(z, t)} := triEdges_triple haz hat hzt
  have hT2_E : triEdges T₂ = {s(b, z), s(b, x), s(z, x)} := triEdges_triple hbz hxb.symm hxz.symm
  have hT3_E : triEdges T₃ = {s(a, c), s(a, x), s(c, x)} := triEdges_triple hac hxa.symm hxc.symm
  have haz_blue : isBlue lt.O s(a, z) :=
    (Finset.mem_inter.mp (by rw [hq_gates]; simp : s(a, z) ∈ sourceGates lt.O q)).2
  have hbz_blue : isBlue lt.O s(b, z) :=
    (Finset.mem_inter.mp (by rw [hq_gates]; simp : s(b, z) ∈ sourceGates lt.O q)).2
  have hat_blue : isBlue lt.O s(a, t) :=
    (Finset.mem_inter.mp (by rw [hq'_gates]; simp : s(a, t) ∈ sourceGates lt.O q')).2
  have hac_red : isRed lt.O s(a, c) :=
    (Finset.mem_sdiff.mp (by rw [hq'_base]; simp : s(a, c) ∈ sourceBaseSet lt.O q')).2
  have haz_q : s(a, z) ∈ triEdges q := sourceGates_subset_triEdges lt.O q (by rw [hq_gates]; simp)
  have hbz_q : s(b, z) ∈ triEdges q := sourceGates_subset_triEdges lt.O q (by rw [hq_gates]; simp)
  have hat_q' : s(a, t) ∈ triEdges q' := sourceGates_subset_triEdges lt.O q' (by rw [hq'_gates]; simp)
  have hac_q' : s(a, c) ∈ triEdges q' := sourceBaseSet_subset_triEdges lt.O q' (by rw [hq'_base]; simp)
  have haz_K : s(a, z) ∈ packEdges lt.K := mem_packEdges_iff.mpr ⟨q, lt.Q_subset_K hqQ, haz_q⟩
  have hbz_K : s(b, z) ∈ packEdges lt.K := mem_packEdges_iff.mpr ⟨q, lt.Q_subset_K hqQ, hbz_q⟩
  have hat_K : s(a, t) ∈ packEdges lt.K := mem_packEdges_iff.mpr ⟨q', lt.Q_subset_K hq'Q, hat_q'⟩
  have hac_K : s(a, c) ∈ packEdges lt.K := mem_packEdges_iff.mpr ⟨q', lt.Q_subset_K hq'Q, hac_q'⟩
  have hne_az_bz : s(a, z) ≠ s(b, z) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact haz h1
  have hne_at_bz : s(a, t) ≠ s(b, z) := by
    intro h; exact hqq' (owner_eq_of_mem_triEdges lt.Q_pack_G hqQ hq'Q hbz_q (h ▸ hat_q'))
  have hne_zt_zx : s(z, t) ≠ s(z, x) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hxt h2.symm
    · exact hxz h1.symm
  have hne_ax_bx : s(a, x) ≠ s(b, x) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hxa h1.symm
  have hne_cx_bx : s(c, x) ≠ s(b, x) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbc h1.symm
    · exact hxc h1.symm
  have hdisj12 : Disjoint (triEdges T₁) (triEdges T₂) := by
    rw [hT1_E, hT2_E, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact hne_az_bz h
    · exact (Finset.mem_sdiff.mp hbx_f).2 (h ▸ haz_K)
    · exact hred_zx (h ▸ haz_blue)
    · exact hne_at_bz h
    · exact (Finset.mem_sdiff.mp hbx_f).2 (h ▸ hat_K)
    · exact hred_zx (h ▸ hat_blue)
    · exact hred_zt (h.symm ▸ hbz_blue)
    · exact hred_zt (h.symm ▸ (Finset.mem_sdiff.mp hbx_f).1)
    · exact hne_zt_zx h
  have hdisj13 : Disjoint (triEdges T₁) (triEdges T₃) := by
    rw [hT1_E, hT3_E, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact hac_red (h ▸ haz_blue)
    · exact (Finset.mem_sdiff.mp hax_f).2 (h ▸ haz_K)
    · exact (Finset.mem_sdiff.mp hcx_f).2 (h ▸ haz_K)
    · exact hac_red (h ▸ hat_blue)
    · exact (Finset.mem_sdiff.mp hax_f).2 (h ▸ hat_K)
    · exact (Finset.mem_sdiff.mp hcx_f).2 (h ▸ hat_K)
    · exact hzt_unocc (h.symm ▸ hac_K)
    · exact hred_zt (h.symm ▸ (Finset.mem_sdiff.mp hax_f).1)
    · exact hred_zt (h.symm ▸ (Finset.mem_sdiff.mp hcx_f).1)
  have hdisj23 : Disjoint (triEdges T₂) (triEdges T₃) := by
    rw [hT2_E, hT3_E, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact hac_red (h ▸ hbz_blue)
    · exact (Finset.mem_sdiff.mp hax_f).2 (h ▸ hbz_K)
    · exact (Finset.mem_sdiff.mp hcx_f).2 (h ▸ hbz_K)
    · exact hac_red (h ▸ (Finset.mem_sdiff.mp hbx_f).1)
    · exact hne_ax_bx h.symm
    · exact hne_cx_bx h.symm
    · exact hzx_unocc (h.symm ▸ hac_K)
    · exact hred_zx (h.symm ▸ (Finset.mem_sdiff.mp hax_f).1)
    · exact hred_zx (h.symm ▸ (Finset.mem_sdiff.mp hcx_f).1)
  have hdisj_rest_of : ∀ (T : Finset V),
      (∀ e ∈ triEdges T, e ∈ triEdges q ∨ e ∈ triEdges q' ∨ e ∉ packEdges lt.K) →
      Disjoint (triEdges T) (packEdges (lt.Q \ {q, q'})) := by
    intro T hT
    rw [Finset.disjoint_left]
    intro e heT heRest
    obtain ⟨r, hr, her⟩ := mem_packEdges_iff.mp heRest
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rcases hT e heT with h1 | h2 | h3
    · exact hr.2.1 (owner_eq_of_mem_triEdges lt.Q_pack_G hr.1 hqQ her h1)
    · exact hr.2.2 (owner_eq_of_mem_triEdges lt.Q_pack_G hr.1 hq'Q her h2)
    · exact h3 (mem_packEdges_iff.mpr ⟨r, lt.Q_subset_K hr.1, her⟩)
  have hT1_rest : Disjoint (triEdges T₁) (packEdges (lt.Q \ {q, q'})) := by
    apply hdisj_rest_of
    intro e he; rw [hT1_E] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl haz_q
    · exact Or.inr (Or.inl hat_q')
    · exact Or.inr (Or.inr hzt_unocc)
  have hT2_rest : Disjoint (triEdges T₂) (packEdges (lt.Q \ {q, q'})) := by
    apply hdisj_rest_of
    intro e he; rw [hT2_E] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl hbz_q
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mp hbx_f).2)
    · exact Or.inr (Or.inr hzx_unocc)
  have hT3_rest : Disjoint (triEdges T₃) (packEdges (lt.Q \ {q, q'})) := by
    apply hdisj_rest_of
    intro e he; rw [hT3_E] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inl hac_q')
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mp hax_f).2)
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mp hcx_f).2)
  let R0 := lt.Q \ {q, q'}
  have hR0_pack : IsTrianglePacking lt.H R0 := lt.Q_pack_H.subset Finset.sdiff_subset
  let R1 := insert T₃ R0
  have hR1_pack : IsTrianglePacking lt.H R1 := hR0_pack.insert hT3_H hT3_rest
  have hT2_R1 : Disjoint (triEdges T₂) (packEdges R1) := by
    rw [packEdges_insert, Finset.disjoint_union_right]
    exact ⟨hdisj23, hT2_rest⟩
  let R2 := insert T₂ R1
  have hR2_pack : IsTrianglePacking lt.H R2 := hR1_pack.insert hT2_H hT2_R1
  have hT1_R2 : Disjoint (triEdges T₁) (packEdges R2) := by
    rw [packEdges_insert, packEdges_insert, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨hdisj12, hdisj13, hT1_rest⟩
  let R3 := insert T₁ R2
  have hR3_pack : IsTrianglePacking lt.H R3 := hR2_pack.insert hT1_H hT1_R2
  have hnot3 : T₃ ∉ R0 := notMem_of_disjoint_packEdges hT3_H.card_eq hT3_rest
  have hnot2 : T₂ ∉ R1 := notMem_of_disjoint_packEdges hT2_H.card_eq hT2_R1
  have hnot1 : T₁ ∉ R2 := notMem_of_disjoint_packEdges hT1_H.card_eq hT1_R2
  have hsub_pair : ({q, q'} : Finset (Finset V)) ⊆ lt.Q := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hR3_card : R3.card = lt.Q.card + 1 := by
    have hle2 : 2 ≤ lt.Q.card := by
      have := Finset.card_le_card hsub_pair
      rwa [Finset.card_pair hqq'] at this
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_insert_of_notMem hnot3]
    change (lt.Q \ {q, q'}).card + 1 + 1 + 1 = lt.Q.card + 1
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_pair, Finset.card_pair hqq']
    omega
  have hQR3 : Q lt.O R3 = R3 := by
    ext T
    simp only [mem_Q_iff, and_iff_left_iff_imp]
    intro hT
    simp only [R3, R2, R1, R0, Finset.mem_insert, Finset.mem_sdiff] at hT
    rcases hT with rfl | rfl | rfl | ⟨hTQ, _⟩
    · exact hT1_red
    · exact hT2_red
    · exact hT3_red
    · exact (mem_Q_iff.mp hTQ).2
  have hmax := lt.max_Q lt.O lt.A R3
    ⟨lt.valid.O_pack, lt.valid.A_pack, lt.valid.A_one_blue, hR3_pack⟩ rfl rfl
  rw [hQR3, hR3_card] at hmax
  dsimp only [LexTriple.Q] at hmax
  omega
