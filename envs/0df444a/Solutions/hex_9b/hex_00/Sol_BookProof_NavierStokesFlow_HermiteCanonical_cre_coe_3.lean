-- Prove2me | solution 3 for BookProof.NavierStokesFlow.HermiteCanonical.cre_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:18.701597+00:00
-- url     : https://prove2.me/submissions/97ebc09c-51fd-4f6e-8a36-3641bcf94ad5

-- Generated from ChapterNavierStokesHermiteCanonical.lean — theorem BookProof.NavierStokesFlow.HermiteCanonical.cre_coe
import Mathlib
import Definitions.hex_d4.hex_3d.Def_ChapterNavierStokesHermiteCanonical
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.HermiteCanonical







open scoped ENNReal



open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.HermiteFarisLavine
theorem solution (x : lpFiniteModes ℕ) (n : ℕ) :
    (((cre x : lpFiniteModes ℕ) : L2I ℕ) : ℕ → ℂ) n
      = (Real.sqrt n : ℂ) * ((x : L2I ℕ) : ℕ → ℂ) (n - 1) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
