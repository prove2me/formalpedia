-- Prove2me | solution 3 for LateralTheory.E.MVSpcPf.pc_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:48:09.036277+00:00
-- url     : https://prove2.me/submissions/0cd24018-51ef-4d6e-8322-cc1c423ff335

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MVSpcPf
variable {R : Type} [CommRing R] {I : Cx R}
theorem solution {K L : Cx R} (φ : K ⟶ L) {m : ℤ} (z z' : Cochain L I m) : pc φ (z - z') = pc φ z - pc φ z' := by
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
