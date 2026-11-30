-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.OrbJ.xiTau_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:58:06.600131+00:00
-- url     : https://prove2.me/submissions/9c6c506b-6929-41e0-960e-523b2902b155

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_ab.hex_b4.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_lam_mul
import Theorems.hex_fc.hex_fe.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_lam_mul
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.OrbJ
open Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Dx2.OrbJ
theorem _root_.solution (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (γ : Formalism.FourierDecayAlt.B.Mat k r)
    (hrel : Formalism.FourierDecayAlt.C6.IsRelevant D γ)
    {ρ : Formalism.FourierDecayAlt.B.Mat k r} (hρ : ρ ∈ Formalism.FourierDecayAlt.C6.Rset γ) (p : Formalism.FourierDecayAlt.B.SS k r)
    (hn : Matrix.of p.1.2 ∈ Nset k r) (hn' : Matrix.of p.2.2 ∈ Nset k r) :
    Formalism.FourierDecayAlt.B.xiTau D (1, 1) (Formalism.FourierDecayAlt.C6.actR γ ρ p) = Formalism.FourierDecayAlt.B.xiTau D (1, 1) p := by
  have hpsi : Complex.exp (Complex.I * (Formalism.FourierDecayAlt.B.lam k r D.z ρ : ℂ)) =
      Complex.exp (Complex.I * (Formalism.FourierDecayAlt.B.lam k r D.z' (γ⁻¹ * ρ * γ) : ℂ)) := hrel.2 ρ hρ
  have e1 : Formalism.FourierDecayAlt.B.lam k r D.z (Matrix.of (Formalism.FourierDecayAlt.C6.actR γ ρ p).1.2) =
      Formalism.FourierDecayAlt.B.lam k r D.z ρ + Formalism.FourierDecayAlt.B.lam k r D.z (Matrix.of p.1.2) :=
    lam_mul D.z D.z_mem hρ.1 hn
  have e2 : Formalism.FourierDecayAlt.B.lam k r D.z' (Matrix.of (Formalism.FourierDecayAlt.C6.actR γ ρ p).2.2) =
      Formalism.FourierDecayAlt.B.lam k r D.z' (γ⁻¹ * ρ * γ) + Formalism.FourierDecayAlt.B.lam k r D.z' (Matrix.of p.2.2) :=
    lam_mul D.z' D.z'_mem hρ.2 hn'
  unfold Formalism.FourierDecayAlt.B.xiTau
  rw [e1, e2]
  generalize Formalism.FourierDecayAlt.B.lam k r D.z ρ = a at *
  generalize Formalism.FourierDecayAlt.B.lam k r D.z' (γ⁻¹ * ρ * γ) = c at *
  generalize Formalism.FourierDecayAlt.B.lam k r D.z (Matrix.of p.1.2) = b
  generalize Formalism.FourierDecayAlt.B.lam k r D.z' (Matrix.of p.2.2) = d
  have e : Complex.I * ((((1, 1) : ℝ × ℝ).1 * (a + b) - ((1, 1) : ℝ × ℝ).2 * (c + d) : ℝ) : ℂ) =
      (Complex.I * (a : ℂ) - Complex.I * (c : ℂ)) +
        Complex.I * ((((1, 1) : ℝ × ℝ).1 * b - ((1, 1) : ℝ × ℝ).2 * d : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_sub, hpsi, div_self (Complex.exp_ne_zero _), one_mul]
end Formalism.FourierDecayAlt.P.Dx2.OrbJ
