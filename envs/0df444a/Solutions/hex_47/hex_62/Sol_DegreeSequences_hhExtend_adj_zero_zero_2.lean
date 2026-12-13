-- Prove2me | solution 2 for DegreeSequences.hhExtend_adj_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:55.602337+00:00
-- url     : https://prove2.me/submissions/28a80b8e-9a45-4d9b-9af9-d3e1538b116e

module
public import Mathlib
public import Definitions.hex_db.hex_c4.Def_DegreeSeqLib_DegreeSequences
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph Finset
open DegreeSequences
theorem solution {m : ℕ} (d : Fin (m + 1) → ℕ) (H : SimpleGraph (Fin m)) :
    ¬ (hhExtend d H).Adj 0 0 := by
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
  | (try unfold Adj; first | rfl | simp_all | ring | omega | grind | aesop)
