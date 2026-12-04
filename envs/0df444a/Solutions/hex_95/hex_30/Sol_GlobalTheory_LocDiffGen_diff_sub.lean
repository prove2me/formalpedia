-- Prove2me | solution 1 for GlobalTheory.LocDiffGen.diff_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:03.773477+00:00
-- url     : https://prove2.me/submissions/569816e8-356b-403b-8d60-06da828c8917

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_b1.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_PsiTower
import Definitions.hex_dc.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_AddCharKernel
import Definitions.hex_76.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDeltaC
import Definitions.hex_b3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDifferentEqLocalGenerator
import Theorems.hex_67.hex_72.Thm_GlobalTheory_LocDiffGen_iF_int
import Theorems.hex_05.hex_74.Thm_PI_CntNotIntW_dualApprox_of
import Theorems.hex_5a.hex_9d.Thm_PI_CntNotIntW_dual_mul_different_integral
import Theorems.hex_9d.hex_6d.Thm_PI_CntNotIntW_locDiff_of
import Theorems.hex_82.hex_2e.Thm_PI_CntNotIntW_small_powers_bound
import Theorems.hex_c0.hex_8d.Thm_PI_CntNotIntW_tensorLiftSurjective
import Theorems.hex_3a.hex_39.Thm_PI_CntNotIntW_trace_dual_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
open GlobalTheory GlobalTheory.LocDiffGen
variable {D : D7}
namespace GlobalTheory.LocDiffGen
theorem _root_.solution (Z : LocDat D) (p : PlF D) (x : 𝓞 D.host.F) (hx : x ∈ differentIdeal ℤ (𝓞 D.host.F)) :
    (Z.δ p)⁻¹ * (D.s.atP p).ιF (x : D.host.F) ∈ 𝒪[(D.s.atP p).Fp] := by
  obtain ⟨t, ht, hne, -, hinv⟩ := PI.CntNotIntW.locDiff_of PI.CntNotIntW.trace_dual_lattice
    (PI.CntNotIntW.dualApprox_of PI.CntNotIntW.small_powers_bound PI.CntNotIntW.tensorLiftSurjective)
    PI.CntNotIntW.small_powers_bound D Z.δ Z.M Z.agree p
  have hB := PI.CntNotIntW.dual_mul_different_integral D t ht x hx
  let w : 𝓞 D.host.F := ⟨_, (mem_integralClosure_iff ℤ D.host.F).2 hB⟩
  have hw : (D.s.atP p).ιF (w : D.host.F) ∈ 𝒪[(D.s.atP p).Fp] := iF_int p w
  have hw' : (D.s.atP p).ιF (w : D.host.F) = (D.s.atP p).ιF t * (D.s.atP p).ιF (x : D.host.F) := by
    rw [← map_mul]; rfl
  have ht0 : (D.s.atP p).ιF t ≠ 0 := right_ne_zero_of_mul hne
  have hδ0 : Z.δ p ≠ 0 := left_ne_zero_of_mul hne
  have e : (Z.δ p)⁻¹ * (D.s.atP p).ιF (x : D.host.F) =
      (D.s.atP p).ιF (w : D.host.F) * (Z.δ p * (D.s.atP p).ιF t)⁻¹ := by
    rw [hw']; field_simp
  rw [e]
  exact mul_mem hw hinv
end GlobalTheory.LocDiffGen
