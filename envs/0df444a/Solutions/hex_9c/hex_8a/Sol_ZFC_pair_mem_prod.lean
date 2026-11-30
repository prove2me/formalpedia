-- Prove2me | solution 1 for ZFC.pair_mem_prod
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T13:54:24.146473+00:00
-- url     : https://prove2.me/submissions/910b585a-fa17-4983-bf2f-dfdee1ea3e4e

import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod
import Theorems.hex_42.hex_10.Thm_ZFC_mem_prod
import Theorems.hex_06.hex_12.Thm_ZFC_pair_inj


universe u
namespace ZFC

theorem _root_.solution {x y a b : ZFC.{u}} : pair a b ∈ prod x y ↔ a ∈ x ∧ b ∈ y := by
  rw [ZFC.mem_prod]
  constructor
  · rintro ⟨x', hx', y', hy', hp⟩
    obtain ⟨rfl, rfl⟩ := ZFC.pair_inj.mp hp
    exact ⟨hx', hy'⟩
  · intro h
    exact ⟨a, h.1, b, h.2, rfl⟩


end ZFC
