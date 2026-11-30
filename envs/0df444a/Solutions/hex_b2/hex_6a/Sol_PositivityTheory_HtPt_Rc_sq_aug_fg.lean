-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.sq_aug_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:11:10.720598+00:00
-- url     : https://prove2.me/submissions/b0999af2-948f-46e9-90f9-27274b7abbed

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Theorems.hex_00.hex_ff.Thm_PositivityTheory_HtPt_Rc_aug_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (hv : v.Integers R) {N : Type} [AddCommGroup N]
    (A : Submodule R (N → C)) (hA : A.FG) : (sqIdeal (augIdeal A)).FG := by
  have hI := aug_fg hv A hA
  have heq : sqIdeal (augIdeal A) = augIdeal A * augIdeal A := by
    rw [Submodule.mul_eq_span_mul_set]
    unfold sqIdeal
    congr 1
    ext h
    simp [Set.mem_mul, eq_comm]
  rw [heq]
  exact hI.mul hI
end PositivityTheory.HtPt.Rc
