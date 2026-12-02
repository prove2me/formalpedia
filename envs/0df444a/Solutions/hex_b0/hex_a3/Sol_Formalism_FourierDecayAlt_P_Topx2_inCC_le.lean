-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx2.inCC_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T03:00:16.167837+00:00
-- url     : https://prove2.me/submissions/e0d9456d-0854-4e4a-a26b-7b3006b8669b

import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_5f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetClassEstimate
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_e5.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FibreExpansionZeroFails
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_1e.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishingAtRelevantPoints
import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section

open scoped Matrix Matrix.Norms.Frobenius in
theorem gN_ge_one_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : g ∈ Formalism.FourierDecayAlt.B.GV k r) : 1 ≤ Formalism.FourierDecayAlt.B.gN g := by
  have hU : gᴴ * Formalism.QuantumDeterminants.Hpk k r * g = Formalism.QuantumDeterminants.Hpk k r := hg
  have hH : Formalism.QuantumDeterminants.Hpk k r ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 ⟨r, by omega⟩) ⟨r, by omega⟩
    by_cases hk : k = 0 <;> simp_all [Formalism.QuantumDeterminants.Hpk]
  have hpos : 0 < ‖Formalism.QuantumDeterminants.Hpk k r‖ := norm_pos_iff.mpr hH
  have h1 : ‖Formalism.QuantumDeterminants.Hpk k r‖ ≤ ‖g‖ * ‖Formalism.QuantumDeterminants.Hpk k r‖ * ‖g‖ := by
    calc ‖Formalism.QuantumDeterminants.Hpk k r‖ = ‖gᴴ * Formalism.QuantumDeterminants.Hpk k r * g‖ := by rw [hU]
      _ ≤ ‖gᴴ * Formalism.QuantumDeterminants.Hpk k r‖ * ‖g‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖gᴴ‖ * ‖Formalism.QuantumDeterminants.Hpk k r‖) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ = ‖g‖ * ‖Formalism.QuantumDeterminants.Hpk k r‖ * ‖g‖ := by rw [Matrix.frobenius_norm_conjTranspose]
  have h2 : 1 ≤ ‖g‖ * ‖g‖ := by
    have : ‖Formalism.QuantumDeterminants.Hpk k r‖ * 1 ≤ ‖Formalism.QuantumDeterminants.Hpk k r‖ * (‖g‖ * ‖g‖) := by
      nlinarith
    exact le_of_mul_le_mul_left this hpos
  have h3 : 1 ≤ ‖g‖ := by nlinarith [norm_nonneg g]
  have h4 : Formalism.FourierDecayAlt.B.gN g = ‖g‖ := by
    unfold Formalism.FourierDecayAlt.B.gN
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    simp [Complex.normSq_eq_norm_sq, Real.rpow_two]
  rw [h4]; exact h3
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A A' : ℝ} {m : ℕ}
    {F : B.Mat k r → E} (hAA : A' ≤ A) (h : B.InCC A m F) : B.InCC A' m F  := by
  obtain ⟨c, hCk, hb⟩ := h
  refine ⟨c, hCk, fun u v hu hv hl g hg => ?_⟩
  have h1 := gN_ge_one_aux hg
  calc B.gN g ^ A' * ‖B.dLR u v F g‖ ≤ B.gN g ^ A * ‖B.dLR u v F g‖ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 hAA) (norm_nonneg _)
    _ ≤ c := hb u v hu hv hl g hg

