-- Prove2me | solution 1 for GlobalTheory.GenericPoints.exists_genFrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:09.989582+00:00
-- url     : https://prove2.me/submissions/aab59dd7-f5c0-4aa9-997f-0f775ebd875d

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_GenericPoints_exists_chart_loc
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_GenericPoints_valR_cocycle
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_61.hex_f3.Thm_GlobalTheory_FormalValue_isUnit_valR
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.GenericPoints
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] {Y Z : Scheme.{0}} {L : LB Z}
namespace GlobalTheory.GenericPoints
theorem _root_.solution (hL : L.IsLB) (ρ : R →+* K) (x : Sp R ⟶ Z) (τ : L.ι → R) (hτ : IsFrm L x τ) :
    ∃ τ' : L.ι → K, IsFrm L (spMap ρ ≫ x) τ' ∧ ∀ j, ⊤ ≤ x ⁻¹ᵁ L.U j → τ' j = ρ (τ j) := by
  obtain ⟨j₀, h₀⟩ := exists_chart_loc hL x
  have h₀' := FormalValue.top_le_comp h₀ (spMap ρ)
  refine ⟨fun j => valR (spMap ρ ≫ x) (L.U j ⊓ L.U j₀) (L.g j j₀).val * ρ (τ j₀), ⟨fun j hj => ?_, fun j j' hj => ?_⟩,
    fun j hj => ?_⟩
  · exact (FormalValue.isUnit_valR _ (L.U j ⊓ L.U j₀) (fun _ hz => ⟨hj hz, h₀' hz⟩) _).mul ((hτ.1 j₀ h₀).map ρ)
  · beta_reduce
    rw [← _root_.mul_assoc, valR_cocycle hL _ (fun _ hz => (hj hz).1) (fun _ hz => (hj hz).2) h₀']
  · have hh : ⊤ ≤ x ⁻¹ᵁ (L.U j ⊓ L.U j₀) := fun _ hz => ⟨hj hz, h₀ hz⟩
    beta_reduce
    rw [hτ.2 j j₀ hh, map_mul, valR_spMap_comp ρ x _ hh]
end GlobalTheory.GenericPoints
