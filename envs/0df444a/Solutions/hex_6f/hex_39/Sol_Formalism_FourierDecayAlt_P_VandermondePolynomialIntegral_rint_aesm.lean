-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.rint_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:15.577401+00:00
-- url     : https://prove2.me/submissions/46370c62-8238-4158-a205-03f318729fd5

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
import Theorems.hex_47.hex_af.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_continuous_psi
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_82.hex_cb.Thm_Formalism_FourierDecayAlt_P_B5_haar_ae
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_de.hex_9e.Thm_Formalism_FourierDecayAlt_P_B6_haar_ae
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_72.hex_09.Thm_Formalism_FourierDecayAlt_P_B6_inv_continuousOn
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_a4.hex_e0.Thm_Formalism_FourierDecayAlt_P_G7_continuous_psi
import Theorems.hex_bf.hex_80.Thm_Formalism_FourierDecayAlt_P_G8_continuous_psi
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_03.hex_0b.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_haar_ae
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_ff.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_mul
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_2c.hex_10.Thm_P2M_PI_MirrorSection__uh_mul_4992d70a4799
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) {F : B.Mat k r → (Wq →L[ℂ] Wp)} (x : B.Mat k r) (hx : x ∈ B.GV k r)
    (hF : ContinuousOn F (B.GV k r)) :
    AEStronglyMeasurable (rint Bs F x) (Bs.μW'.prod Bs.μN) := by
  haveI := Formalism.FourierDecayAlt.P.B6.haar_sigmaFinite Bs.haarN
  haveI := Formalism.FourierDecayAlt.P.B6.haar_sigmaFinite Bs.haarW'
  set S : Set (Mt k r × Mt k r) := {y | (Matrix.of y.1 : B.Mat k r) ∈ UWset k r Bs.z' ∧ (Matrix.of y.2 : B.Mat k r) ∈ Formalism.QuantumDeterminants.Nset k r}
    with hS
  have hWc' := (P.weyl_subgroup_closed k r Bs.z').closed
  have hNc := (P.unipotent_radical_closed k r).closed
  have hSc : IsClosed S := (hWc'.preimage continuous_fst).inter (hNc.preimage continuous_snd)
  have hinv : ContinuousOn (fun y : Mt k r × Mt k r => (Matrix.of y.1 : B.Mat k r)⁻¹) S :=
    (P.B6.inv_continuousOn k r).comp continuous_fst.continuousOn (fun y hy => hy.1.1)
  have hπ' : ContinuousOn (fun y : Mt k r × Mt k r => Bs.π' (Matrix.of y.1 : B.Mat k r)⁻¹) S :=
    Bs.π'_cont.comp hinv (fun y hy => Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hy.1)
  have hm : ContinuousOn (fun y : Mt k r × Mt k r => x * Matrix.of y.2 * Matrix.of y.1) S :=
    ((continuousOn_const.mul continuous_snd.continuousOn).mul continuous_fst.continuousOn)
  have hmem : ∀ y ∈ S, x * Matrix.of y.2 * Matrix.of y.1 ∈ B.GV k r := fun y hy =>
    Formalism.QuantumDeterminants.WeylGroupFacts.uh_mul (Formalism.QuantumDeterminants.WeylGroupFacts.uh_mul hx hy.2.1) hy.1.1
  have hFc : ContinuousOn (fun y : Mt k r × Mt k r => F (x * Matrix.of y.2 * Matrix.of y.1)) S := hF.comp hm hmem
  have hψ : Continuous fun y : Mt k r × Mt k r => star (psi k r Bs.z' cStd (Matrix.of y.2)) :=
    continuous_star.comp ((continuous_psi Bs.z' cStd).comp continuous_snd)
  have hcont : ContinuousOn (rint Bs F x) S := by
    unfold rint
    exact hψ.continuousOn.smul (hFc.clm_comp hπ')
  have h1 := hcont.aestronglyMeasurable (μ := Bs.μW'.prod Bs.μN) hSc.measurableSet
  have hae : ∀ᵐ y ∂(Bs.μW'.prod Bs.μN), y ∈ S := by
    have a1 : ∀ᵐ y ∂(Bs.μW'.prod Bs.μN), (Matrix.of y.1 : B.Mat k r) ∈ UWset k r Bs.z' :=
      Measure.quasiMeasurePreserving_fst.ae (Formalism.FourierDecayAlt.P.B6.haar_ae Bs.haarW')
    have a2 : ∀ᵐ y ∂(Bs.μW'.prod Bs.μN), (Matrix.of y.2 : B.Mat k r) ∈ Formalism.QuantumDeterminants.Nset k r :=
      Measure.quasiMeasurePreserving_snd.ae (Formalism.FourierDecayAlt.P.B6.haar_ae Bs.haarN)
    filter_upwards [a1, a2] with y h1 h2 using ⟨h1, h2⟩
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h1
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
