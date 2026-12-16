-- Prove2me | solution 1 for Liu2026.hq_star
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:22:59.567579+00:00
-- url     : https://prove2.me/submissions/068138bb-49f9-42c7-999f-9b24fe786731

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (h : Matrix (Fin 2) (Fin 2) ℂ) (hh : h ∈ Hq) : hᴴ ∈ Hq := by
  obtain ⟨α, β, rfl⟩ := hh
  refine ⟨(starRingEnd ℂ) α, -β, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

end Liu2026

