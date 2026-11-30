-- Prove2me | solution 1 for ReciprocityTheory.PGsh.L2.SecondCohomologyLattice.algebraMap_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T14:23:02.444808+00:00
-- url     : https://prove2.me/submissions/d233a86a-7513-4e1a-826e-48d556e03746

import Definitions.hex_63.hex_be.Def_ReciprocityTheory_DualLattices_TensorSpan
import Definitions.hex_ef.hex_5a.Def_Lemmata_MiscLemmasL_Imports
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
open Module
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
theorem _root_.solution [IsFractionRing R C] {r : R} (hr : r ≠ 0) : algebraMap R C r ≠ 0 := by
  intro h0
  exact hr ((IsFractionRing.injective R C) (by simpa using h0))
end ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
