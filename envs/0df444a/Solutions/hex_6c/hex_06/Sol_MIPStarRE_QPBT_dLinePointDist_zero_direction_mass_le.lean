-- Prove2me | solution 1 for MIPStarRE.QPBT.dLinePointDist_zero_direction_mass_le
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T21:59:22.391787+00:00
-- url     : https://prove2.me/submissions/44d0e846-41ca-45a1-a208-1a89470cb0b8

-- Generated proof for MIPStarRE.QPBT.dLinePointDist_zero_direction_mass_le.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_fd.hex_32.Def_QPBT_QPBT_Games_CondLinear
import Definitions.hex_6b.hex_c7.Def_QPBT_QPBT_Games_DistributionAux
import Definitions.hex_30.hex_0b.Def_QPBT_QPBT_Observables_LineDefs
import Definitions.hex_55.hex_df.Def_QPBT_QPBT_Test_LowDegreeGame
import Mathlib
import Mathlib.Analysis.MeanInequalitiesPow
import Theorems.hex_7f.hex_4d.Thm_MIPStarRE_QPBT_dLineDescOf_ldDLineCL

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT

/-! # Discarded zero-direction mass

## References

Paper `lem:qld-xz-lines`, lines 950--963.
-/



open MIPStarRE.QPBT
open LIDT.MIPStarRE.LDT

theorem solution (L : _root_.MIPStarRE.QPBT.LdParams) :
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.dLinePointDist L) (fun sample =>
      if sample.1.direction = 0 then 1 else 0) ≤
      1 / Fintype.card (_root_.MIPStarRE.QPBT.ScalarQ L) := by
  classical
  let last : Fin L.m := ⟨L.m - 1, by have := L.hm; omega⟩
  let coord : _root_.MIPStarRE.QPBT.LdIndex L := .inr last
  have hmap : (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.LdSpace L)).map (fun raw => raw coord) =
      _root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.ScalarQ L) := by
    change (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.LdSpace L)).map
      (fun raw => (Equiv.funSplitAt coord (_root_.MIPStarRE.QPBT.ScalarQ L) raw).1) = _
    rw [← _root_.MIPStarRE.QPBT.Distribution.map_map, _root_.MIPStarRE.QPBT.uniformDistribution_map_equiv,
      _root_.MIPStarRE.QPBT.uniformDistribution_map_fst]
  have hzero : _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.LdSpace L))
      (fun raw => if raw coord = 0 then (1 : ℝ) else 0) =
      1 / Fintype.card (_root_.MIPStarRE.QPBT.ScalarQ L) := by
    rw [← _root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.LdSpace L))
      (fun raw => raw coord) (fun value => if value = 0 then (1 : ℝ) else 0), hmap]
    simp [_root_.LIDT.MIPStarRE.LDT.avgOver, _root_.MIPStarRE.QPBT.uniformDistribution_weight_apply, mul_ite]
  unfold _root_.MIPStarRE.QPBT.dLinePointDist _root_.MIPStarRE.QPBT.clDistribution
  rw [_root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map, _root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map]
  refine le_trans (_root_.LIDT.MIPStarRE.LDT.avgOver_mono _ _ _ ?_) hzero.le
  intro raw
  dsimp only
  rw [_root_.MIPStarRE.QPBT.dLineDescOf_ldDLineCL]
  split_ifs with hdir hcoord hcoord
  · exact le_rfl
  · exfalso
    apply hcoord
    have hlast := congrFun hdir last
    change _root_.MIPStarRE.QPBT.prefixProjection (_root_.MIPStarRE.QPBT.chiIndex L (_root_.MIPStarRE.QPBT.LdSpace.seed raw))
      (_root_.MIPStarRE.QPBT.LdSpace.direction raw) last = 0 at hlast
    have hindex : ¬ last.val < (_root_.MIPStarRE.QPBT.chiIndex L (_root_.MIPStarRE.QPBT.LdSpace.seed raw)).val := by
      have := (_root_.MIPStarRE.QPBT.chiIndex L (_root_.MIPStarRE.QPBT.LdSpace.seed raw)).isLt
      dsimp [last]
      omega
    simpa [_root_.MIPStarRE.QPBT.prefixProjection, hindex, _root_.MIPStarRE.QPBT.LdSpace.direction, coord] using hlast
  · norm_num
  · exact le_rfl
