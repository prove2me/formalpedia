-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx3.maj_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:27:58.025976+00:00
-- url     : https://prove2.me/submissions/6205babc-09e1-410e-a647-eb3f3308773c

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_36.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialMapProper
import Definitions.hex_d7.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SectionDecomposition
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Theorems.hex_06.hex_f6.Thm_Formalism_FourierDecayAlt_P_Dx3_b_fin
import Theorems.hex_64.hex_2e.Thm_Formalism_FourierDecayAlt_P_Dx3_integrable_unipotent_norm_rpow_neg
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ca.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sigmaF
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_95.hex_1b.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_compact
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx3
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Dx3
theorem _root_.solution (D : B.RealPlaceData k r Wp Wq) (a b : ℝ)
    (ha : 4 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤ a)
    (hb : 4 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤ b) :
    Integrable (fun p : B.SS k r => B.gN (Matrix.of p.1.2) ^ (-a) * B.gN (Matrix.of p.2.2) ^ (-b)) D.μSS := by
  have := P.Dx2.OrbJ.sigmaF D.haarW
  have := P.Dx2.OrbJ.sigmaF D.haarN
  have := P.Dx2.OrbJ.sigmaF D.haarW'
  have : IsFiniteMeasure D.μW := b_fin D.haarW (P.weyl_subgroup_compact k r D.z D.z_mem D.T_pos)
  have : IsFiniteMeasure D.μW' := b_fin D.haarW' (P.weyl_subgroup_compact k r D.z' D.z'_mem D.T'_pos)
  have i1 : Integrable (fun q : Mt k r × Mt k r => (1 : ℝ) * B.gN (Matrix.of q.2) ^ (-a)) (D.μW.prod D.μN) :=
    (integrable_const (1 : ℝ)).mul_prod (integrable_unipotent_norm_rpow_neg D.haarN a ha)
  have i2 : Integrable (fun q : Mt k r × Mt k r => (1 : ℝ) * B.gN (Matrix.of q.2) ^ (-b)) (D.μW'.prod D.μN) :=
    (integrable_const (1 : ℝ)).mul_prod (integrable_unipotent_norm_rpow_neg D.haarN b hb)
  have i3 := i1.mul_prod i2
  unfold B.RealPlaceData.μSS
  simpa only [one_mul] using i3
end Formalism.FourierDecayAlt.P.Dx3
