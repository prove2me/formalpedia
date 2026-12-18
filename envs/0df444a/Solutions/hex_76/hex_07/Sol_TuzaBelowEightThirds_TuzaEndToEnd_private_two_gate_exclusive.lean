-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.private_two_gate_exclusive
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:05:45.869367+00:00
-- url     : https://prove2.me/submissions/cfffc5ae-f698-4227-9707-0a6fc451c67c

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
import Theorems.hex_bc.hex_c3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_two_gate_contradiction

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q J₁ J₂ : Finset V}
    (hJ1 : IsCheckTri lt J₁) (hcs1 : checkSources lt J₁ = {q})
    (hJ2 : IsCheckTri lt J₂) (hq2 : q ∈ checkSources lt J₂)
    (hcard2 : (checkSources lt J₂).card = 2) : False := by
  obtain ⟨_, a0, b0, z0, x0, _, _, _, _, _, _, _, _, _, hverts0, hapex0,
      hJ1_eq, hfree0, _, hJ1'_chk, _, hred_zx0, hzx0_unocc⟩ :=
    one_gate_private_exists hJ1 hcs1
  obtain ⟨r₁, r₂, w, u, v, d₁, d₂, x, hrne, hcs2, hwu, hwv, huv, hwd1, hd1u, hwd2, hd2v,
      hxw, hxd1, hxd2, hxu, hxv, hJ2_eq, hJ2_base, _, _, _,
      hr1_eq, hr1_base, hr1_gates, hr1_verts, hr1_apex,
      hr2_eq, hr2_base, hr2_gates, hr2_verts, hr2_apex,
      hr1_free, hr2_free, _, _, _⟩ :=
    two_gate_contact hJ2 hcard2
  have hqQ : q ∈ lt.Q := checkSources_subset_Q lt J₁ (by rw [hcs1]; simp)
  have hJ2_red_unocc : s(u, v) ∉ packEdges lt.K :=
    hJ2.red_edge_unoccupied (by rw [hJ2_base]; simp)
  have hJ2_red : isRed lt.O s(u, v) :=
    (Finset.mem_sdiff.mp (by rw [hJ2_base]; simp : s(u, v) ∈ sourceBaseSet lt.O J₂)).2
  have hclose : ∀ (q' : Finset V) (b' c' z' t' : V),
      q' ∈ lt.Q → q ≠ q' →
      w ≠ b' → b' ≠ z' → w ≠ z' → w ≠ c' → w ≠ t' → z' ≠ t' →
      x ≠ b' → x ≠ c' → x ≠ z' → x ≠ t' →
      q = {w, b', z'} → sourceBaseSet lt.O q = {s(w, b')} →
      sourceGates lt.O q = {s(w, z'), s(b', z')} →
      sourceBaseVerts lt.O q = {w, b'} → sourceApexSet lt.O q = {z'} →
      q' = {w, c', t'} → sourceBaseSet lt.O q' = {s(w, c')} →
      sourceGates lt.O q' = {s(w, t'), s(c', t')} →
      sourceBaseVerts lt.O q' = {w, c'} →
      J₂ = {w, z', t'} → isRed lt.O s(z', t') → s(z', t') ∉ packEdges lt.K →
      freeApices lt q = {x} → freeApices lt q' = {x} → False := by
    intro q' b' c' z' t' hq'Q hqq' hwb' hb'z' hwz' hwc' hwt' hz't'
      hxb' hxc' hxz' hxt' hq_w hq_bw hq_gw hq_vw hq_aw hq'_w hq'_bw hq'_gw hq'_vw
      hJ2_w hred_z't' hz't'_unocc hfq hfq'
    have hx0_eq : x0 = x := Finset.mem_singleton.mp (by rw [← hfq, hfree0]; simp)
    have hz0_eq : z0 = z' := Finset.mem_singleton.mp (by rw [← hq_aw, hapex0]; simp)
    have hb'_in_0 : b' = a0 ∨ b' = b0 := by
      have hmem : b' ∈ ({a0, b0} : Finset V) := by rw [← hverts0, hq_vw]; simp
      simpa using hmem
    have hchk_b' : IsCheckTri lt ({b', z', x} : Finset V) := by
      subst hx0_eq; subst hz0_eq
      rcases hb'_in_0 with rfl | rfl
      · exact hJ1_eq ▸ hJ1
      · exact hJ1'_chk
    have hbc' : b' ≠ c' := by
      intro hEq
      subst hEq
      have hm1 : s(w, b') ∈ triEdges q :=
        sourceBaseSet_subset_triEdges lt.O q (by rw [hq_bw]; simp)
      have hm2 : s(w, b') ∈ triEdges q' :=
        sourceBaseSet_subset_triEdges lt.O q' (by rw [hq'_bw]; simp)
      exact hqq' (owner_eq_of_mem_triEdges lt.Q_pack_G hqQ hq'Q hm1 hm2)
    have hx_q : x ∈ freeApices lt q := by rw [hfq]; simp
    have hx_q' : x ∈ freeApices lt q' := by rw [hfq']; simp
    obtain ⟨_, _, _, _, _, _, hwx_f, hb'x_f⟩ :=
      freePage_destruct hq_w hq_bw hq_vw hwb' hx_q
    obtain ⟨_, _, _, hFp'_eq, _, _, _, hc'x_f⟩ :=
      freePage_destruct hq'_w hq'_bw hq'_vw hwc' hx_q'
    have hFp' : IsFreePage lt q' {w, c', x} := hFp'_eq ▸ mem_freeApices_iff.mp hx_q'
    have hred_z'x : isRed lt.O s(z', x) := by rw [← hz0_eq, ← hx0_eq]; exact hred_zx0
    have hz'x_unocc : s(z', x) ∉ packEdges lt.K := by rw [← hz0_eq, ← hx0_eq]; exact hzx0_unocc
    exact private_two_gate_contradiction hqQ hq'Q hqq' hwb' hwc' hbc' hwz' hb'z' hwt' hz't'
      hxw hxb' hxc' hxz' hxt' hq_gw hq'_bw hq'_gw hJ2 hJ2_w hred_z't' hz't'_unocc
      hchk_b' hred_z'x hz'x_unocc hFp' hwx_f hb'x_f hc'x_f
  have hq_in_12 : q = r₁ ∨ q = r₂ := by
    rw [hcs2, Finset.mem_insert, Finset.mem_singleton] at hq2
    exact hq2
  rcases hq_in_12 with rfl | rfl
  · exact hclose r₂ d₁ d₂ u v (checkSources_subset_Q lt J₂ (by rw [hcs2]; simp)) hrne
      hwd1 hd1u hwu hwd2 hwv huv hxd1 hxd2 hxu hxv
      hr1_eq hr1_base hr1_gates hr1_verts hr1_apex
      hr2_eq hr2_base hr2_gates hr2_verts
      hJ2_eq hJ2_red hJ2_red_unocc hr1_free hr2_free
  · exact hclose r₁ d₂ d₁ v u (checkSources_subset_Q lt J₂ (by rw [hcs2]; simp)) hrne.symm
      hwd2 hd2v hwv hwd1 hwu huv.symm hxd2 hxd1 hxv hxu
      hr2_eq hr2_base hr2_gates hr2_verts hr2_apex
      hr1_eq hr1_base hr1_gates hr1_verts
      (by rw [hJ2_eq]; ext y; simp; tauto)
      (by simpa [Sym2.eq_swap] using hJ2_red)
      (by simpa [Sym2.eq_swap] using hJ2_red_unocc)
      hr2_free hr1_free
