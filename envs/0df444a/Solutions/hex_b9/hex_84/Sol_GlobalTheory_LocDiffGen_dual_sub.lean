-- Prove2me | solution 1 for GlobalTheory.LocDiffGen.dual_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:07.067111+00:00
-- url     : https://prove2.me/submissions/88943729-e71a-4b98-b4aa-1765281b8036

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_8d.Thm_PI_LocDualGen_Psi_addCharKernel
import Theorems.hex_ee.hex_82.Thm_PI_LocDualGen_Top_psi_tower
import Theorems.hex_7e.hex_04.Thm_PI_LocDualGen_Top_tr_smul
import Theorems.hex_6b.hex_51.Thm_PI_UnitaryGroupMassFormula_CntFormula_DeltaC_mem_of_isIntegral_fp
import Theorems.hex_34.hex_6c.Thm_PI_UnitaryGroupMassFormula_CntFormula_DeltaC_trace_mem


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
theorem _root_.solution (Z : LocDat D) (p : PlF D) (z : (D.s.atP p).Fp)
    (hz : haveI := (D.s.atP p).ellPrime; ∀ c ∈ 𝒪[(D.s.atP p).Fp],
      ‖Algebra.trace ℚ_[Loc.resChar p] (D.s.atP p).Fp (c * z)‖ ≤ 1) :
    Z.δ p * z ∈ 𝒪[(D.s.atP p).Fp] := by
  haveI : Fact (Loc.resChar p).Prime := (D.s.atP p).ellPrime
  obtain ⟨-, hδ, -, hO, hpsi, -⟩ := Z.agree p
  have hx : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p * z) ∈ (Z.M p).L.O := by
    rw [← (Z.M p).L.additive_character_dual_ring]
    intro y hy
    rw [hO] at hy
    rw [hpsi]
    have e : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p * z) * y *
        algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)⁻¹ = y * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep z := by
      have e2 : Z.δ p * z * (Z.δ p)⁻¹ = z := by field_simp
      rw [← e2, map_mul (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep) (Z.δ p * z) (Z.δ p)⁻¹, e2]
      ring
    rw [e]
    refine (PI.LocDualGen.Top.psi_tower PI.LocDualGen.Psi.addCharKernel (D.s.atP p) _).2 ?_
    rw [map_neg, PI.LocDualGen.Top.tr_smul, map_neg, norm_neg]
    exact hz _ (PI.UnitaryGroupMassFormula.CntFormula.DeltaC.trace_mem (D.s.atP p) hy)
  rw [hO, (D.s.atP p).O_def] at hx
  have hi : IsIntegral 𝒪[(D.s.atP p).Fp] (Z.δ p * z) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom 𝒪[(D.s.atP p).Fp] (D.s.atP p).Fp (D.s.atP p).Ep)
      (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep).injective).1 hx
  exact PI.UnitaryGroupMassFormula.CntFormula.DeltaC.mem_of_isIntegral_fp (D.s.atP p) hi
end GlobalTheory.LocDiffGen
