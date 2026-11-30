-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.free_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:38:43.124483+00:00
-- url     : https://prove2.me/submissions/09899c5c-c996-465e-8380-edd2baf46d6c

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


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
theorem _root_.solution (hv : v.Integers R) {Y : Type} (A : Submodule R (Y → C)) (hA : A.FG) :
    Module.Free R A := by
  classical
  haveI := hv.hom_inj.isDomain
  haveI := ValuationRing.of_integers v hv
  haveI : Module.Finite R A := Module.Finite.iff_fg.mpr hA
  haveI : Module.Flat R A := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    intro m hm
    obtain ⟨⟨r, hr⟩, h⟩ := (Submodule.mem_torsion_iff m).1 hm
    have hr0 : algebraMap R C r ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero hr (hv.hom_inj (by simpa using h0))
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext y
    have h1 : algebraMap R C r * (m : Y → C) y = 0 := by
      have h2 := congrArg (fun z : A => (z : Y → C) y) h
      simpa [Algebra.smul_def] using h2
    simpa using (mul_eq_zero.1 h1).resolve_left hr0
  exact Module.free_of_flat_of_isLocalRing
end PositivityTheory.HtPt.Rc
