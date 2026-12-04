-- Prove2me | solution 1 for GlobalTheory.Orb.conj_mem_kerSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:29.197421+00:00
-- url     : https://prove2.me/submissions/13f99246-2ea4-4fc3-b50b-265d6da75038

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Theorems.hex_f9.hex_0e.Thm_GlobalTheory_Orb_coe_mem_kerSet
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ Q W)
omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] ho hc
namespace GlobalTheory.Orb
theorem _root_.solution (k : K) (g : G) : (k : G)⁻¹ * (g * k) ∈ kerSet r ↔ g ∈ kerSet r := by
  by_cases hg : g ∈ K
  · lift g to K using hg
    refine (coe_mem_kerSet (r := r) (k := k⁻¹ * (g * k))).trans (Iff.trans ?_ coe_mem_kerSet.symm)
    rw [map_mul, map_mul, map_inv, inv_mul_eq_one, right_eq_mul]
  · refine iff_of_false ?_ ?_
    · rintro ⟨x, -, e⟩
      have : (k : G)⁻¹ * (g * k) ∈ K := e ▸ x.2
      rw [K.mul_mem_cancel_left (inv_mem k.2), K.mul_mem_cancel_right k.2] at this
      exact hg this
    · rintro ⟨x, -, rfl⟩
      exact hg x.2
end GlobalTheory.Orb
