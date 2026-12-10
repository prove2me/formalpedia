-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.existsOUPos_oup_sub_oup
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:37:28.126398+00:00
-- url     : https://prove2.me/submissions/5f469757-1cc2-41c8-b222-5e41fc55dc52

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution (B : VerifierBase) {L : Lang} (h : ExistsOUPos B (InOUP B) L) :
    InOUP B L := by
  rcases h with ⟨p, M, w, hp, _, hM, hwlen, hcomp, hsound⟩
  rcases hM with ⟨q, V, v, hq, hV, hvlen, hMcomp, hMsound⟩
  refine ⟨fun n => p n + q (n + p n),
          fun x wv => V (x ++ wv.take (p x.length)) (wv.drop (p x.length)),
          fun n => w n ++ v (n + p n),
          B.poly_add hp (B.poly_comp_add hp hq),
          B.verif_pair_and hp hq hV,
          fun n => by rw [List.length_append, hwlen n, hvlen (n + p n)],
          ?_, ?_⟩
  · intro x hx
    dsimp only
    have hMx : M (x ++ w x.length) := hcomp x hx
    have hlen : (x ++ w x.length).length = x.length + p x.length := by
      rw [List.length_append, hwlen x.length]
    rw [List.take_left' (hwlen x.length), List.drop_left' (hwlen x.length), ← hlen]
    exact hMcomp (x ++ w x.length) hMx
  · intro x u hu hacc
    dsimp only at hu hacc
    let u1 := u.take (p x.length)
    let u2 := u.drop (p x.length)
    have hu1_len : u1.length = p x.length := by simp only [u1, List.length_take, hu]; omega
    have hu2_len : u2.length = q (x.length + p x.length) := by simp only [u2, List.length_drop, hu]; omega
    have hxu_len : (x ++ u1).length = x.length + p x.length := by rw [List.length_append, hu1_len]
    rcases hMsound (x ++ u1) u2 (by rw [hxu_len]; exact hu2_len) hacc with ⟨hMu, hu2eq⟩
    rcases hsound x u1 hu1_len hMu with ⟨hlx, hu1eq⟩
    refine ⟨hlx, ?_⟩
    have hsplit : u = u1 ++ u2 := (List.take_append_drop (p x.length) u).symm
    rw [hsplit, hu1eq, hu2eq, hxu_len]
