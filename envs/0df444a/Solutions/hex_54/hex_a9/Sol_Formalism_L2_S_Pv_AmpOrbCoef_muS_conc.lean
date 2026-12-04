-- Prove2me | solution 1 for Formalism.L2.S.Pv.AmpOrbCoef.muS_conc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:02.987164+00:00
-- url     : https://prove2.me/submissions/a08d832c-2e6a-4460-8ffa-9d080a704032

import Definitions.hex_0a.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZFinal
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_1e.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpTrans
import Definitions.hex_3b.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HzOfInWb
import Definitions.hex_b0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpOrbCoef
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_23.hex_d9.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_uh_mul
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ff.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_mul
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_bc.hex_50.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_uh_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_67.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_measurableSet_UH
import Theorems.hex_c9.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_compl
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_2c.hex_10.Thm_P2M_PI_MirrorSection__uh_mul_4992d70a4799
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_d4.hex_f9.Thm_PI_WBL_Cv_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpOrbCoef
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.AmpOrbPf
namespace Formalism.L2.S.Pv.AmpOrbCoef
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)} [SigmaFinite μW] [SigmaFinite μN]
    (hW : ∀ᵐ x ∂μW, Matrix.of x ∈ UWset k r z) (hN : ∀ᵐ x ∂μN, Matrix.of x ∈ Nset k r) :
    muS μW μN {x | Matrix.of x ∉ UH (Hpk k r)} = 0 := by
  have hm : Measurable (fun p : Mt k r × Mt k r => fun i j => (Matrix.of p.1 * Matrix.of p.2) i j) := by
    apply Continuous.measurable
    exact continuous_pi fun i => continuous_pi fun j => (Continuous.matrix_mul continuous_fst continuous_snd).matrix_elem i j
  set m : Mt k r × Mt k r → Mt k r := fun p => fun i j => (Matrix.of p.1 * Matrix.of p.2) i j with hmdef
  have hmuS : muS μW μN = (μW.prod μN).map m := rfl
  have hset : {x : Mt k r | Matrix.of x ∉ UH (Hpk k r)} = {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)}ᶜ := rfl
  rw [hmuS, hset, Measure.map_apply hm (Formalism.MainNotions.BesselShellMomentBounds.measurableSet_UH k r).compl]
  have g1 : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z := Measure.quasiMeasurePreserving_fst.ae hW
  have g2 : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.2 ∈ Nset k r := Measure.quasiMeasurePreserving_snd.ae hN
  have g : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 * Matrix.of p.2 ∈ UH (Hpk k r) := by
    filter_upwards [g1, g2] with p h1 h2
    exact WeylGroupFacts.uh_mul h1.1 h2.1
  rw [ae_iff] at g
  exact g
end Formalism.L2.S.Pv.AmpOrbCoef
