-- Prove2me | solution 1 for GlobalTheory.Mass.PrimMean.exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:47:54.095526+00:00
-- url     : https://prove2.me/submissions/06b86cc5-1548-4007-a2db-fa132cea830f

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_f9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibres
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_fe.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticesMoveWithIsometriesStatement
import Definitions.hex_11.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassSubspaceCyclicDiscriminantLeStatement
import Definitions.hex_db.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FewOrbitsSubspacesHermitianLatticeDiscriminantStatement
import Definitions.hex_ed.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExtensionTotallyDefiniteHermitianStatement
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumTransportEquivariantStatement
import Definitions.hex_a1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumMonoSubadditiveStatement
import Definitions.hex_b9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumRestrictSliceStatement
import Definitions.hex_60.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassIntegralLatticesDiscriminantOrderLeStatement
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBound
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_05.hex_81.Thm_GlobalTheory_Mass_LocWitt_Rel_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.PrimMean
namespace GlobalTheory.Mass.PrimMean
theorem _root_.solution (n X j s l c : ℝ) (m : ℕ) (hm : (m : ℝ) = s) (hn : 1 ≤ n) (hX : n ≤ X) (hl : 0 ≤ l)
    (hc : c ≤ n ^ (1 + l)) :
    c * (n ^ ((j + l) / 2) * (X * X ^ ((s + l) / 2)) * (n * X) ^ (2 * m + 1)) ≤
      n ^ (j / 2) * X ^ ((9 * s + 8 + 4 * l) / 2) := by
  have n0 : 0 < n := by linarith
  have X0 : 0 < X := by linarith
  have e1 : n ^ ((j + l) / 2) = n ^ (j / 2) * n ^ (l / 2) := by
    rw [← Real.rpow_add n0]; congr 1; ring
  have b1 : c ≤ X ^ (1 + l) := hc.trans (Real.rpow_le_rpow n0.le hX (by linarith))
  have b2 : n ^ (l / 2) ≤ X ^ (l / 2) := Real.rpow_le_rpow n0.le hX (by linarith)
  have b3 : (n * X) ^ (2 * m + 1) ≤ X ^ (4 * s + 2) := by
    have : (n * X) ^ (2 * m + 1) ≤ (X * X) ^ (2 * m + 1) := by gcongr
    refine this.trans (le_of_eq ?_)
    rw [← hm, ← sq, ← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have e2 : X ^ ((9 * s + 8 + 4 * l) / 2) =
      X ^ (1 + l) * (X ^ (l / 2) * (X * X ^ ((s + l) / 2)) * X ^ (4 * s + 2)) := by
    have : X * X ^ ((s + l) / 2) = X ^ (1 + (s + l) / 2) := by rw [Real.rpow_add X0, Real.rpow_one]
    rw [this, ← Real.rpow_add X0, ← Real.rpow_add X0, ← Real.rpow_add X0]
    congr 1
    ring
  rw [e1, e2]
  calc c * (n ^ (j / 2) * n ^ (l / 2) * (X * X ^ ((s + l) / 2)) * (n * X) ^ (2 * m + 1))
      ≤ X ^ (1 + l) * (n ^ (j / 2) * X ^ (l / 2) * (X * X ^ ((s + l) / 2)) * X ^ (4 * s + 2)) := by
        gcongr
    _ = _ := by ring
end GlobalTheory.Mass.PrimMean
