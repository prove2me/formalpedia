-- Prove2me | solution 1 for GlobalTheory.FrameLog.rmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:41:18.043344+00:00
-- url     : https://prove2.me/submissions/a64182c6-da8f-4362-8db1-ab309a422bca

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
import Theorems.hex_5a.hex_12.Thm_GlobalTheory_FrameLog_mem_dom_iff_good
import Theorems.hex_32.hex_ea.Thm_GlobalTheory_FrameLog_Good_mul_par

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E N)
variable {X}
namespace GlobalTheory.FrameLog
theorem _root_.solution {x g : Frame X.Ψ N} (hx : x ∈ X.dom) (hg : ∀ τ, Par X.p0 (mat g τ)) : rmul x g ∈ X.dom :=
  (mem_dom_iff_good X).2 fun τ => ((mem_dom_iff_good X).1 hx τ).mul_par X (hg τ)
end GlobalTheory.FrameLog
