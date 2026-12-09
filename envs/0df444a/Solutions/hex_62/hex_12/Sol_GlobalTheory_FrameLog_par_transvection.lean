-- Prove2me | solution 1 for GlobalTheory.FrameLog.par_transvection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:03:00.446903+00:00
-- url     : https://prove2.me/submissions/6a6c8d78-7ae7-48be-a96e-3da321647429

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_cd.Thm_GlobalTheory_LiftsToDetOne_transvection
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
namespace GlobalTheory.FrameLog
theorem _root_.solution {p : ℕ} {i j : Fin N} (hij : i ≠ j) (h : (j : ℕ) < p → (i : ℕ) < p) (t : ℂ) :
    Par p (transvection i j t) := by
  refine ⟨by rw [det_transvection_of_ne _ _ hij]; exact one_ne_zero, fun a c hc ha => ?_⟩
  have : a ≠ c := by rintro rfl; exact ha hc
  rw [transvection, Matrix.add_apply, one_apply_ne this, single_apply_of_ne, add_zero]
  rintro ⟨rfl, rfl⟩
  exact ha (h hc)
end GlobalTheory.FrameLog
