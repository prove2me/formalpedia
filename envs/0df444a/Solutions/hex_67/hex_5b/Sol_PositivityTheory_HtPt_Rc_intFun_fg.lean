-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.intFun_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:07:31.933271+00:00
-- url     : https://prove2.me/submissions/43a0171d-6d5b-4ed8-9fc7-80d1f92b4f2d

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Theorems.hex_da.hex_8b.Thm_PositivityTheory_HtPt_Rc_pi_span_fg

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
theorem _root_.solution (Y : Type) [Finite Y] : (intFun (C := C) R Y).FG := by
  have heq : intFun (C := C) R Y =
      Submodule.pi Set.univ (fun _ : Y => (Submodule.span R {(1 : C)} : Submodule R C)) := by
    ext f
    simp only [Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_span_singleton,
      Algebra.smul_def, mul_one]
    exact Iff.rfl
  rw [heq]
  exact pi_span_fg 1 Y
end PositivityTheory.HtPt.Rc
