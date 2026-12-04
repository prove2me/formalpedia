-- Prove2me | solution 1 for GlobalTheory.ZH.PreSec.exists_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:28.508832+00:00
-- url     : https://prove2.me/submissions/99321eb9-64d4-4733-b6db-61a9ee191cef

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PreSec
open GlobalTheory.Points GlobalTheory.ExpansionLinear
namespace GlobalTheory.ZH.PreSec
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) {J : Type} [Fintype J]
    [DecidableEq J] (W : M.Z.Opens) (b : Matrix J J Ω)
    (hb : ∀ z ∈ W, (RatModel.Lat.const M J).E z = Submodule.span (M.O z) (Set.range b)) :
    ∃ B C : Matrix J J Γ(M.Z, W), C * B = 1 ∧ ((W : Set M.Z).Nonempty → ∀ i l, valF M.pt W (B i l) = b i l) := by
  by_cases hW : (W : Set M.Z).Nonempty
  swap
  · exact ⟨1, 1, _root_.mul_one _, fun h => absurd h hW⟩
  have h1 : ∀ z ∈ W, ∃ c : Matrix J J Ω, (∀ i l, c i l ∈ M.O z) ∧ c * b = 1 := fun z hz => by
    have : ∀ i, ∃ c : J → M.O z, ∑ l, c l • b l = Pi.single i 1 := fun i =>
      (Submodule.mem_span_range_iff_exists_fun _).1 (hb z hz ▸ Submodule.subset_span ⟨i, rfl⟩)
    choose c hc using this
    refine ⟨Matrix.of fun i l => (c i l : Ω), fun i l => (c i l).2, Matrix.ext fun i j => ?_⟩
    have := congrFun (hc i) j
    rw [Finset.sum_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact this.trans (by rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl)
  obtain ⟨c, -, hc⟩ := h1 _ hW.some_mem
  have h2 : ∀ i l, c i l ∈ M.ringOn W := fun i l => RatModel.mem_ringOn.2 fun z hz => by
    obtain ⟨c', h, h'⟩ := h1 z hz
    rw [Matrix.left_inv_eq_left_inv hc h']
    exact h i l
  have h3 : ∀ i l, b i l ∈ M.ringOn W := fun i l => RatModel.mem_ringOn.2 fun z hz =>
    (RatModel.Lat.mem_const_iff M).1 (hb z hz ▸ Submodule.subset_span ⟨i, rfl⟩) l
  choose B hB using fun i l => (RatModel.mem_ringOn_iff_exists hW).1 (h3 i l)
  choose C hC using fun i l => (RatModel.mem_ringOn_iff_exists hW).1 (h2 i l)
  refine ⟨Matrix.of B, Matrix.of C, Matrix.ext fun i j => M.res_injective W hW ?_, fun _ => hB⟩
  have := congrFun (congrFun hc i) j
  rw [Matrix.mul_apply] at this ⊢
  rw [map_sum, Matrix.one_apply, apply_ite (M.res W hW), map_one, map_zero, ← Matrix.one_apply, ← this]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_mul, M.res_apply, M.res_apply, Matrix.of_apply, Matrix.of_apply, hB, hC]
end GlobalTheory.ZH.PreSec
