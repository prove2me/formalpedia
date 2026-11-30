-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_isDualBasis_oneBlockForms_3d71cfff492b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:43:43.802674+00:00
-- url     : https://prove2.me/submissions/7c3b85b9-002d-4ff8-8830-204e58aa2db5

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
import Theorems.hex_4d.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_isIntegral_of_mem_standard_40ef3cd3cebd
import Theorems.hex_a2.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_smul_oneBlockForms_apply_d76ba91a65ed
import Theorems.hex_cb.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_int_comb_oneBlockForms_85f229a384a6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K] {e r : ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
theorem _root_.solution (om : Module.Basis (Fin (e + 1)) ℤ (𝓞 K)) :
    IsDualBasis (HermLattice.standard K (r + 1)).lattice (oneBlockForms (r := r) om) := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg p
    have hj := congrFun hg (oneBlockIndex e r p).2
    rw [sum_smul_oneBlockForms_apply] at hj
    have h0 : ∑ a, g ((oneBlockIndex e r).symm (a, (oneBlockIndex e r p).2)) • om a = 0 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      simpa [map_sum, map_zsmul] using hj
    have := (Fintype.linearIndependent_iff.mp om.linearIndependent) _ h0 (oneBlockIndex e r p).1
    simpa using this
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩ v hv
    obtain ⟨t, ht⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp
      (isIntegral_of_mem_standard hv (oneBlockIndex e r p).2)
    refine ⟨om (oneBlockIndex e r p).1 * t, ?_⟩
    rw [map_mul, ht]
    simp [oneBlockForms]
  · intro χ hχ
    have hi : ∀ j, IsIntegral ℤ (χ j) := by
      intro j
      obtain ⟨a, ha⟩ := hχ (Pi.single j 1) (Submodule.subset_span ⟨j, rfl⟩)
      have h1 : χ ⬝ᵥ (Pi.single j 1 : Fin (r + 1) → K) = χ j := by simp
      rw [← h1, ← ha]
      exact RingOfIntegers.isIntegral_coe a
    obtain ⟨c, hc⟩ := exists_int_comb_oneBlockForms om χ hi
    rw [← hc]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
