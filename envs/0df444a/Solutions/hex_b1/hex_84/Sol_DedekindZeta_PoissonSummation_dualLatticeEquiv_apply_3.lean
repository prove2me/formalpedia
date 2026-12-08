-- Prove2me | solution 3 for DedekindZeta.PoissonSummation.dualLatticeEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:39.995893+00:00
-- url     : https://prove2.me/submissions/c8b3e4d0-14c7-4d66-847d-f8f74572b02f

import Mathlib
import Definitions.hex_09.hex_26.Def_DedekindZeta_PoissonSummation
set_option autoImplicit true
open MeasureTheory Module
open scoped FourierTransform RealInnerProductSpace
open DedekindZeta DedekindZeta.PoissonSummation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
variable {d : ℕ} (b : Basis (Fin d) ℤ L)
theorem solution (w : dualLattice L) (i : Fin d) :
    dualLatticeEquiv L b w i = (dualLatticeBasis L b).repr w i := by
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
  | (try unfold dualLatticeEquiv; try unfold dualLatticeBasis; try unfold repr; first | rfl | simp_all | ring | omega | grind | aesop)
