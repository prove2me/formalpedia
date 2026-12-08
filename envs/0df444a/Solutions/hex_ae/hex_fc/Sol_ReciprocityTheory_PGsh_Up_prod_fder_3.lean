-- Prove2me | solution 3 for ReciprocityTheory.PGsh.Up.prod_fder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:08.186778+00:00
-- url     : https://prove2.me/submissions/7d06d416-6c35-4250-8160-cfde965c5a22

import Definitions.hex_bd.hex_13.Def_ReciprocityTheory_DualLattices_ColengthSqBlockVandermonde
import Definitions.hex_da.hex_6f.Def_ReciprocityTheory_DualLattices_ExistsUnitMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {v : Valuation C NNReal}
theorem solution {n : ℕ} (a : Fin n → C) : ∏ τ, fder a τ = discr a := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fder; try unfold discr; first | rfl | omega | ring | norm_num | simp_all | grind)
