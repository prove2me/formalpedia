-- Prove2me | solution 1 for GlobalTheory.Orb.real_kerSet_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:22:52.678904+00:00
-- url     : https://prove2.me/submissions/dd0d8be3-aea4-4a80-b9dc-01d1e1779b19

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Theorems.hex_5b.hex_60.Thm_GlobalTheory_Orb_isOpen_kerSet
import Theorems.hex_71.hex_ac.Thm_GlobalTheory_Orb_isCompact_kerSet
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.LocGL
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group Q] (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G} (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
  {F : G → ℂ}
include ho hc
variable {r : K →* Q} (hr : Function.Surjective r) (hk : IsOpen (r.ker : Set K))
include hk
namespace GlobalTheory.Orb
theorem _root_.solution : (μ.real (kerSet r) : ℂ) ≠ 0 := by
  exact_mod_cast ENNReal.toReal_ne_zero.2 ⟨((isOpen_kerSet ho hk).measure_pos μ ⟨1, 1, one_mem _, rfl⟩).ne',
    (isCompact_kerSet hc hk).measure_ne_top⟩
end GlobalTheory.Orb
