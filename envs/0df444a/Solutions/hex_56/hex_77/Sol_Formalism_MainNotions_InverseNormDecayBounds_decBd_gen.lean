-- Prove2me | solution 1 for Formalism.MainNotions.InverseNormDecayBounds.decBd_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:09.436533+00:00
-- url     : https://prove2.me/submissions/8e8caaf3-fd97-4373-a799-12700c186e93

import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
import Theorems.hex_0b.hex_b2.Thm_Formalism_MainNotions_InverseNormDecayBounds_gN_rpow_le
import Theorems.hex_19.hex_3a.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_ds_inv_adj
import Theorems.hex_ff.hex_99.Thm_Formalism_MainNotions_LeviCoordinates_discrete_series_unitary_rep
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InverseNormDecayBounds
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H] {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
namespace Formalism.MainNotions.InverseNormDecayBounds
theorem _root_.solution {σ : Formalism.FourierDecayAlt.B.Mat k r → (H →L[ℂ] H)} (hσ : IsDSHpk k r ε lam σ) {w0 : H} {a : ℝ}
    (ha : 0 ≤ a) (hD : DiagonalMatrixCoefficientPowerDecay σ w0 a) {y g : Formalism.FourierDecayAlt.B.Mat k r} (hy : y ∈ UH (Hpk k r))
    (hg : g ∈ UH (Hpk k r)) : DecBd σ a (σ y w0) (σ g w0) := by
  obtain ⟨C, hC⟩ := hD
  have hmul := (Formalism.MainNotions.LeviCoordinates.discrete_series_unitary_rep hσ).2.1
  refine ⟨max C 0 * (Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g) ^ a, fun x hx => ?_⟩
  have hyi := uh_inv hy
  have hz : y⁻¹ * x * g ∈ UH (Hpk k r) := uh_mul (uh_mul hyi hx) hg
  have heq : ⟪σ y w0, σ x (σ g w0)⟫_ℂ = ⟪w0, σ (y⁻¹ * x * g) w0⟫_ℂ := by
    have hyy : (y⁻¹)⁻¹ = y := Matrix.nonsing_inv_nonsing_inv y (isUnit_of_uh hy)
    have h1 := Formalism.MainNotions.DiscreteSeriesInnerProducts.ds_inv_adj hσ hyi w0 (σ x (σ g w0))
    rw [hyy] at h1
    rw [h1, hmul _ (uh_mul hyi hx) _ hg, hmul _ hyi _ hx]
    rfl
  rw [heq]
  calc ‖⟪w0, σ (y⁻¹ * x * g) w0⟫_ℂ‖ ≤ C * Formalism.FourierDecayAlt.B.gN (y⁻¹ * x * g) ^ (-a) := hC _ hz
    _ ≤ max C 0 * Formalism.FourierDecayAlt.B.gN (y⁻¹ * x * g) ^ (-a) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    _ ≤ max C 0 * ((Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g) ^ a * Formalism.FourierDecayAlt.B.gN x ^ (-a)) :=
        mul_le_mul_of_nonneg_left (gN_rpow_le hx hy hg ha) (le_max_right _ _)
    _ = max C 0 * (Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g) ^ a * Formalism.FourierDecayAlt.B.gN x ^ (-a) := by ring
end Formalism.MainNotions.InverseNormDecayBounds
