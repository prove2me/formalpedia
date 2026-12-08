-- Prove2me | solution 4 for ChromaticReconstruction.psum_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:01:24.92721+00:00
-- url     : https://prove2.me/submissions/6768f093-b30f-4e97-971f-cb385dd7e40d

import Definitions.hex_ba.hex_e4.Def_RequestProject_CompStructure
import Definitions.hex_5c.hex_71.Def_RequestProject_RecoverP
set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
theorem solution (j a : ℕ) : psum j {a} = (a : ℤ) ^ j := by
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
