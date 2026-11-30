-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_LVs_left_mul__d94abcf56e15
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:59:55.037404+00:00
-- url     : https://prove2.me/submissions/af6e8dc8-84cd-48c7-b3b5-1f6b2ae8f723

import Mathlib
import Definitions.hex_aa.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ScalarSectionCompactBlockInvariant
import Definitions.hex_b2.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ContDiffOnSecondCayleyBlockEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
open PositivityTheory.Rg.Sw
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PositivityTheory.Rg.Sw.LVs
theorem _root_.solution (F : M2 n → ℂ) (U : Set (M2 n)) (hU : IsOpen U) (hF : ContDiffOn ℂ ∞ F U) (M x : M2 n)
    (hx : M * x ∈ U) (N : ℕ) (v : Fin N → M2 n) :
    iteratedFDeriv ℂ N (fun y => F (M * y)) x v = iteratedFDeriv ℂ N F (M * x) (fun i => M * v i) := by
  have hV' : IsOpen (mulLc M ⁻¹' U) := hU.preimage (mulLc M).continuous
  have key := (mulLc M).iteratedFDerivWithin_comp_right hF hU.uniqueDiffOn hV'.uniqueDiffOn
    (show mulLc M x ∈ U from hx) (i := N) (by exact_mod_cast le_top)
  have e1 : iteratedFDerivWithin ℂ N (F ∘ mulLc M) (mulLc M ⁻¹' U) x = iteratedFDeriv ℂ N (F ∘ mulLc M) x :=
    iteratedFDerivWithin_of_isOpen N hV' (show x ∈ mulLc M ⁻¹' U from hx)
  have e2 : iteratedFDerivWithin ℂ N F U (mulLc M x) = iteratedFDeriv ℂ N F (mulLc M x) :=
    iteratedFDerivWithin_of_isOpen N hU (show mulLc M x ∈ U from hx)
  have key' : iteratedFDeriv ℂ N (F ∘ mulLc M) x =
      (iteratedFDeriv ℂ N F (mulLc M x)).compContinuousLinearMap (fun _ => mulLc M) :=
    e1.symm.trans (key.trans (congrArg (fun A => ContinuousMultilinearMap.compContinuousLinearMap A
      (fun _ : Fin N => mulLc M)) e2))
  exact congrArg (fun A => A v) key'
end PositivityTheory.Rg.Sw.LVs
