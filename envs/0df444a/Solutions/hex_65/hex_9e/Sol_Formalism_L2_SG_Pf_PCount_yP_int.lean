-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.yP_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:42:01.111691+00:00
-- url     : https://prove2.me/submissions/8617d5b0-f4f1-4ba9-9978-f8b45a60f17c

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Theorems.hex_da.hex_bc.Thm_P2M_Formalism_L2_SG_Pf_PCount_alg_mem_O__cefdfc679062
import Theorems.hex_e5.hex_30.Thm_Formalism_L2_SG_Pf_PCount_iotaE_alg
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution (Zd : LocDat D) (p : PlF D) (hd1 : Zd.δ p ∈ 𝒪[(D.s.atP p).Fp])
    (hd2 : (Zd.δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp])
    (hu1 : (D.s.atP p).ιE ((uP p : ℚ) : D.host.E) ∈ (D.s.atP p).O)
    (hu2 : (D.s.atP p).ιE (((uP p : ℚ) : D.host.E))⁻¹ ∈ (D.s.atP p).O) :
    algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (yP Zd p) ∈ (D.s.atP p).O ∧
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (yP Zd p)⁻¹ ∈ (D.s.atP p).O := by
  have eu : ((uP p : ℚ) : D.host.E) = algebraMap D.host.F D.host.E ((uP p : ℚ) : D.host.F) :=
    (map_ratCast (algebraMap D.host.F D.host.E) _).symm
  have eu' : (((uP p : ℚ) : D.host.E))⁻¹ = algebraMap D.host.F D.host.E (((uP p : ℚ) : D.host.F))⁻¹ := by
    rw [map_inv₀, eu]
  rw [eu, iotaE_alg] at hu1
  rw [eu', iotaE_alg, map_inv₀] at hu2
  unfold yP
  refine ⟨?_, ?_⟩
  · rw [map_mul]; exact Subring.mul_mem _ (alg_mem_O' p hd1) hu1
  · rw [mul_inv, map_mul]; exact Subring.mul_mem _ (alg_mem_O' p hd2) hu2
end Formalism.L2.SG.Pf.PCount
