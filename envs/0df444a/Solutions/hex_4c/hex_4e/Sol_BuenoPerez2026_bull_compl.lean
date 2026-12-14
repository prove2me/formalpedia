-- Prove2me | solution 1 for BuenoPerez2026.bull_compl
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:05:57.391331+00:00
-- url     : https://prove2.me/submissions/55e7c653-10dc-4384-9f43-f8ed093bf36b

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution {n : ℕ} {G : SimpleGraph (Fin n)} {u a b v : Fin n}
    (hB : IsGenBull G u a b v) : IsGenBull Gᶜ a v u b := by
  obtain ⟨hnd, hua, hab, hbv, hub, huv, hav, hw⟩ := hB
  have hd : u ≠ a ∧ u ≠ b ∧ u ≠ v ∧ a ≠ b ∧ a ≠ v ∧ b ≠ v := by
    simp [List.nodup_cons] at hnd; tauto
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [List.nodup_cons]
    exact ⟨⟨h5, Ne.symm h1, h4⟩, ⟨Ne.symm h3, Ne.symm h6⟩, h2⟩
  · exact (SimpleGraph.compl_adj G a v).2 ⟨h5, hav⟩
  · exact (SimpleGraph.compl_adj G v u).2 ⟨Ne.symm h3, fun h => huv h.symm⟩
  · exact (SimpleGraph.compl_adj G u b).2 ⟨h2, hub⟩
  · intro h; exact ((SimpleGraph.compl_adj G a u).1 h).2 hua.symm
  · intro h; exact ((SimpleGraph.compl_adj G a b).1 h).2 hab
  · intro h; exact ((SimpleGraph.compl_adj G v b).1 h).2 hbv.symm
  · intro w hwa hwv hwu hwb
    obtain ⟨x1, x2, x3, x4⟩ := hw w hwu hwa hwb hwv
    exact ⟨(SimpleGraph.compl_adj G w v).2 ⟨hwv, x4⟩, (SimpleGraph.compl_adj G w u).2 ⟨hwu, x3⟩,
      fun h => ((SimpleGraph.compl_adj G w a).1 h).2 x1, fun h => ((SimpleGraph.compl_adj G w b).1 h).2 x2⟩


