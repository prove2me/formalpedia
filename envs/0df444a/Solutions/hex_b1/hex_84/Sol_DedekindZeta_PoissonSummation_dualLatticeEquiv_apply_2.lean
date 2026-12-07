-- Prove2me | solution 2 for DedekindZeta.PoissonSummation.dualLatticeEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:34.303661+00:00
-- url     : https://prove2.me/submissions/48482ee2-b986-4f4c-a1ac-292839b8cdd9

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
  rfl
