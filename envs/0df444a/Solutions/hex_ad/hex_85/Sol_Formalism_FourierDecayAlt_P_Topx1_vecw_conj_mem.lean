-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:59.344533+00:00
-- url     : https://prove2.me/submissions/dbd3012d-a28a-4b5d-8147-eeb9a39c727b

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_92.hex_e6.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_fix_of_fix
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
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
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution (S : B.RealPlaceData k r Wp Wq) {ν' : Fin (2 * r + k + 1) → ℂ} {m₀ : B.Mat k r}
    (hbase : D.IsBaseFrame S ν' m₀) {hB : B.Mat k r} (hhB : hB ∈ UWset k r S.z') :
    m₀ * hB * m₀⁻¹ ∈ UWset k r S.z := by
  obtain ⟨hν, hνz, hνν, ⟨hmU, hmfix⟩, hmz⟩ := hbase
  have um := WeylGroupFacts.isUnit_of_uh hmU
  refine ⟨WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul hmU hhB.1) (WeylGroupFacts.uh_inv hmU), fun a => ?_, ?_⟩
  · have h1 := hmfix a a.isLt
    have i1 := vecw_fix_of_fix um h1.1
    have i2 := vecw_fix_of_fix um h1.2
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, i1, (hhB.2.1 a).1, h1.1]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, i2, (hhB.2.1 a).2, h1.2]
  · have hμ : ((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 (div_pos S.T'_pos S.T_pos)
      exact_mod_cast this.ne'
    have hz : S.z = (((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ))⁻¹ • (m₀ *ᵥ S.z') := by
      rw [hmz, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have hmi : m₀⁻¹ *ᵥ (m₀ *ᵥ S.z') = S.z' := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ um, Matrix.one_mulVec]
    calc (m₀ * hB * m₀⁻¹) *ᵥ S.z
        = (m₀ * hB * m₀⁻¹) *ᵥ ((((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ))⁻¹ • (m₀ *ᵥ S.z')) := by
          rw [← hz]
      _ = (((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ))⁻¹ • (m₀ *ᵥ S.z') := by
          rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmi, hhB.2.2]
      _ = S.z := hz.symm
end Formalism.FourierDecayAlt.P.Topx1
