-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.erdos_evans_welsh
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:22:10.935083+00:00
-- url     : https://prove2.me/submissions/a42a00f8-36f4-4f05-9639-447facacb0fd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9f.hex_c4.Thm_ConantFreitagMubayiTerry2026_main_semifield
import Theorems.hex_f3.hex_50.Thm_ConantFreitagMubayiTerry2026_isAffinePlane_affineLines
import Theorems.hex_bb.hex_3e.Thm_ConantFreitagMubayiTerry2026_projective_completion
import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {P : Type} [Finite P] (L : Set (Set P)) (hL : IsPartialPlane L) :
    ∃ (P' : Type) (_ : Finite P') (L' : Set (Set P')), IsProjectivePlane L' ∧ Embeds L L' := by
  -- Step 1 (main theorem): `L` embeds in the affine plane of a finite semifield.
  obtain ⟨F, instField, instFintype, -, mul, hmul, -, f, g, hf, hg, hinc⟩ := main_semifield L hL
  -- Step 2: that coordinate plane is an affine plane.
  have hA : IsAffinePlane (affineLines F mul) := isAffinePlane_affineLines hmul
  -- Step 3: a finite affine plane embeds in a finite projective plane.
  obtain ⟨P', hP', L', f', g', hproj, ⟨hf', hg', hinc'⟩, -⟩ :=
    projective_completion (affineLines F mul) hA
  -- Step 4: compose the two embeddings.
  exact ⟨P', hP', L', hproj, fun p => f' (f p), fun l => g' (g l), hf'.comp hf, hg'.comp hg,
    fun p l hp => hinc' _ _ (hinc p l hp)⟩
