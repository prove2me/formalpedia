-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointPinNorm.hSsgs_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:34:52.725178+00:00
-- url     : https://prove2.me/submissions/151e31e1-c488-4ab1-af9e-c9e01554a49f

import Mathlib
import Definitions.hex_a4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPin
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_e8.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinNorm
import Theorems.hex_d8.hex_53.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_norm_xiTau
import Theorems.hex_44.hex_47.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_hs_left
import Theorems.hex_2a.hex_b0.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_hs_right
import Theorems.hex_aa.hex_7b.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_hs_smul
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_12.hex_73.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_jf_equiv
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPinNorm
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
  Formalism.L2.SG.Pf.Carrier.JointQuot Formalism.L2.SG.Pf.Carrier.EnergyFinal Formalism.L2.SG.Pf.Carrier.EnergyPlace
  Formalism.L2.SG.Pf.Carrier.JointPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace Formalism.L2.SG.Pf.Carrier.JointPinNorm
theorem _root_.solution : HSsgs := by
  intro k r Wp Wq _ _ _ _ _ _ D F p hp g
  have hj := Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.jf_equiv D F p hp g
  unfold rho at hj
  have hh : Matrix.of p.1.1 ∈ UWset k r D.z := hp.1
  have hh' : (Matrix.of p.2.1)⁻¹ ∈ UWset k r D.z' := Formalism.FourierDecayAlt.P.BigCellInversePair.uw_inv hp.2.2.1
  calc ‖hsVec (JF D F (sgs p g))‖
        = ‖hsVec ((D.π (Matrix.of p.1.1)).comp ((JF D F (sgs p g)).comp (D.π' (Matrix.of p.2.1)⁻¹)))‖ := by
          rw [hs_left _ (D.π_unitary _ hh), hs_right _ (D.π'_unitary _ hh')]
    _ = ‖hsVec ((xiTau D (1, 1) p)⁻¹ • JF D F g)‖ := by rw [hj]
    _ = ‖hsVec (JF D F g)‖ := hs_smul _ (by rw [norm_inv, norm_xiTau, inv_one]) _
end Formalism.L2.SG.Pf.Carrier.JointPinNorm
