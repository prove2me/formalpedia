-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.ThetaSum.support_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:39.521099+00:00
-- url     : https://prove2.me/submissions/be928c5f-7565-4851-9c4f-1151dfc208e4

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SummableGaussianCoset
import Definitions.hex_e6.hex_ea.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_LatSumPi
import Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.ThetaSum
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.ThetaSum
theorem _root_.solution {gf : Matrix ι ι (A F)} (hu : IsUnit gf.det) {φ : (ι → A F) → ℂ}
    (hφ : SB φ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ι → F, φ (gf *ᵥ fun j => algebraMap F (A F) (x j)) ≠ 0 →
      ∀ j, ∃ r : 𝓞 F, (r : F) = (N : F) * x j := by
  obtain ⟨-, -, -, -, -, -, hInt, -, hCpt, -⟩ := GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F
  have hcont : ∀ j, Continuous fun y : ι → A F => (gf⁻¹ *ᵥ y) j := fun j =>
    (continuous_apply j).comp (continuous_const.matrix_mulVec continuous_id)
  have hK : IsCompact (⋃ j, (fun y : ι → A F => (gf⁻¹ *ᵥ y) j) '' tsupport φ) :=
    isCompact_iUnion fun j => hφ.2.isCompact.image (hcont j)
  obtain ⟨N, hN, hNK⟩ := hCpt _ hK
  refine ⟨N, hN, fun x hx j => ?_⟩
  have hmem := subset_tsupport φ (Function.mem_support.2 hx)
  have h1 : (gf⁻¹ *ᵥ (gf *ᵥ fun j => algebraMap F (A F) (x j))) j = algebraMap F (A F) (x j) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have h2 := hNK _ (Set.mem_iUnion.2 ⟨j, _, hmem, h1⟩)
  have h3 : (N : A F) * algebraMap F (A F) (x j) = algebraMap F (A F) ((N : F) * x j) := by
    rw [map_mul, map_natCast]
  rw [h3] at h2
  exact (hInt _).1 h2
end GlobalTheory.CompanionTheory.SW.ThetaSum
