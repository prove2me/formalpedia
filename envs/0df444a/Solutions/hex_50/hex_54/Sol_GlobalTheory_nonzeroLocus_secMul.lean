-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_secMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:07:48.313585+00:00
-- url     : https://prove2.me/submissions/ce0f29ff-b341-43ab-8a6f-571b8b921f70

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_mem_nonzeroLocus_iff_powFn
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_secMul

set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {l m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (s : (lbPow L m).Sec) (t : (lbPow L n).Sec) :
    nonzeroLocus (secMul s t) = nonzeroLocus s ⊓ nonzeroLocus t := by
  refine SetLike.ext fun y => ?_
  have key : ∀ J, y ∈ powChart L J → (y ∈ nonzeroLocus (secMul s t) ↔ y ∈ nonzeroLocus s ⊓ nonzeroLocus t) :=
    fun J hJ => by
      rw [mem_nonzeroLocus_iff_powFn _ hJ, powFn_secMul, gs_mul _ y _ hJ, IsUnit.mul_iff, Opens.mem_inf,
        mem_nonzeroLocus_iff_powFn s hJ, mem_nonzeroLocus_iff_powFn t hJ]
  constructor
  · intro hy
    obtain ⟨J, hJ⟩ := exists_chart_of_mem_nonzeroLocus hy
    exact (key J hJ).1 hy
  · intro hy
    obtain ⟨J, hJ⟩ := exists_chart_of_mem_nonzeroLocus (Opens.mem_inf.1 hy).1
    exact (key J hJ).2 hy
end GlobalTheory
