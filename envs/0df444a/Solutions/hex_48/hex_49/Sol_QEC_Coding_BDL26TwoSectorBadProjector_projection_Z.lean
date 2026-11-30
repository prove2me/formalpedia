-- Prove2me | solution 1 for QEC.Coding.BDL26TwoSectorBadProjector.projection_Z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T23:54:07.930766+00:00
-- url     : https://prove2.me/submissions/0a67feba-d58e-44de-befa-3e0551692a78

import Definitions.hex_b5.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_Gibbs
import Definitions.hex_ec.hex_8c.Def_QEC_Coding_CSS_GibbsSyndrome_Selection
import Definitions.hex_ff.hex_8e.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_TwoSectorBadProjector
import Theorems.hex_25.hex_50.Thm_QEC_Coding_CSSGibbs_selectedProjector_starProjection


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TwoSectorBadProjector
open Classical Semantics BDL26FiniteTannerSquare BDL26CSSHamiltonian
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26TwoSectorBadProjector._p2m_local_instance_06cc962c0b_24
attribute [local instance] QEC.Coding.BDL26TwoSectorBadProjector._p2m_local_instance_06cc962c0b_25
namespace QEC.Coding.BDL26TwoSectorBadProjector
theorem _root_.solution (BZ : Finset (ZImage S n)) : IsStarProjection (PZ S n BZ) :=
  CSSGibbs.selectedProjector_starProjection _ _ (row_orthogonal S n) _
end QEC.Coding.BDL26TwoSectorBadProjector
