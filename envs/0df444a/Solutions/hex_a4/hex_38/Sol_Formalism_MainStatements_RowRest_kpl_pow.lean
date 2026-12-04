-- Prove2me | solution 1 for Formalism.MainStatements.RowRest.kpl_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:58:02.804306+00:00
-- url     : https://prove2.me/submissions/cff03a2a-8b81-44db-ac59-4c63a8f6518c

import Definitions.hex_01.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinGlob
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
import Definitions.hex_08.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HsNormSqEqHilbertSchmidtSq
import Definitions.hex_d0.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyNF
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
import Definitions.hex_99.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyKM
import Definitions.hex_32.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLocSec
import Definitions.hex_af.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyConst
import Definitions.hex_4b.hex_5e.Def_Formalism_HermitianCurvature_StatementPN
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_ae.hex_64.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_HilbertSchmidtDiagonalInvariant
import Theorems.hex_d4.hex_a6.Thm_Formalism_MainStatements_RowRest_rd_pos
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_37.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx2_rd_pos
import Theorems.hex_48.hex_ba.Thm_Formalism_FourierDecayAlt_P_Jx3_rd_pos
import Theorems.hex_a8.hex_50.Thm_Formalism_FourierDecayAlt_P_Jx4_rd_pos
import Theorems.hex_36.hex_32.Thm_Formalism_FourierDecayAlt_P_Jx7_rd_pos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_6e.hex_23.Thm_Formalism_FourierDecayAlt_P_S6x2_rd_pos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_04.hex_f8.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_rd_pos
import Theorems.hex_a5.hex_17.Thm_Formalism_L2_SG_Pf_Carrier_EnergyKM_sum_closed
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj
  Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocJEq Formalism.L2.SG.Pf.Carrier
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
namespace Formalism.MainStatements.RowRest
theorem _root_.solution (D : D7) : Kpl D ^ D.R.f = 2 ^ (D.R.f * (D.R.rS + 1)) *
    (Formalism.FourierDecayAlt.PN.abelian₂ D.host.rdE D.R.rS D.R.k D.R.f *
      D.host.rdE ^ (((D.R.f * D.R.rS * (D.R.rS + 1) * (8 * D.R.rS + 10) : ℕ) : ℝ) / 3)) := by
  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hrd := rd_pos D
  set r := D.R.rS
  set S : ℕ := ∑ j ∈ Finset.range r, 4 * (j + 1) * (2 * (j + 1) + D.R.k) with hS
  have h1 : ∏ a : Fin r, (lamB D a ^ (2 * (Formalism.QuantumDeterminants.Mdim D.R.k r a - 1)))⁻¹ = D.host.rdE ^ S := by
    have e : ∀ a : Fin r, (lamB D a ^ (2 * (Formalism.QuantumDeterminants.Mdim D.R.k r a - 1)))⁻¹ =
        D.host.rdE ^ (4 * (r - 1 - a.val + 1) * (2 * (r - 1 - a.val + 1) + D.R.k)) := fun a => by
      have ha : r - 1 - a.val + 1 = r - a.val := by have := a.2; omega
      unfold lamB Formalism.QuantumDeterminants.Mdim
      rw [inv_pow, inv_inv, ← pow_mul, ha, Nat.add_sub_cancel]
      congr 1
      ring
    rw [Finset.prod_congr rfl fun a _ => e a, Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun a => 4 * (r - 1 - a + 1) * (2 * (r - 1 - a + 1) + D.R.k)) r,
      Finset.sum_range_reflect (fun j => 4 * (j + 1) * (2 * (j + 1) + D.R.k)) r]
  have h3 : (3 : ℝ) * S = 4 * r * (r + 1) * (2 * r + 1) + 6 * D.R.k * r * (r + 1) := by
    exact_mod_cast EnergyKM.sum_closed r D.R.k
  unfold Kpl Formalism.FourierDecayAlt.PN.abelian₂
  rw [h1, mul_pow, ← pow_mul, ← pow_mul, mul_comm (r + 1) D.R.f]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hrd]
  congr 1
  push_cast [Nat.cast_sub hk]
  linear_combination ((D.R.f : ℝ) / 3) * h3
end Formalism.MainStatements.RowRest
