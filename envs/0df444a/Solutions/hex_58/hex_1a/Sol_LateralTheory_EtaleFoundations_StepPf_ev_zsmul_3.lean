-- Prove2me | solution 3 for LateralTheory.EtaleFoundations.StepPf.ev_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:39.836279+00:00
-- url     : https://prove2.me/submissions/a0ec5914-13d6-40fe-81b0-45422d652f88

import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
import Definitions.hex_7d.hex_65.Def_Development_EtaleCohomology_TateTwists_StepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.StepPf
open LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R] {C J T : Cx R}
theorem solution {U : Scheme.{0}} {w : ℤ} (c : ℤ) (f : Tens C J U w) (q : Ix w) : (c • f) q = c • f q := by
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
