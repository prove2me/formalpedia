-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.all_of_sysP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:29:05.856257+00:00
-- url     : https://prove2.me/submissions/5fbcb01a-6ee7-42d5-a5fb-a1dd45f112b6

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution {E ι : Type} [Field E] {P0 : Finset ι} {f : Option {p // p ∈ P0} → AddSubgroup E}
    {g : ι → AddSubgroup E} (hn : f none = ⨅ p : {p // p ∉ P0}, g p.1) (hs : ∀ p, f (some p) = g p.1)
    (t : E) : t ∈ ⨅ j, f j ↔ ∀ p, t ∈ g p := by
  rw [AddSubgroup.mem_iInf]
  constructor
  · intro h p
    by_cases hp : p ∈ P0
    · rw [← hs ⟨p, hp⟩]; exact h (some ⟨p, hp⟩)
    · have := h none
      rw [hn, AddSubgroup.mem_iInf] at this
      exact this ⟨p, hp⟩
  · intro h j
    cases j with
    | none => rw [hn, AddSubgroup.mem_iInf]; exact fun p => h p.1
    | some p => rw [hs]; exact h p.1
end Formalism.L2.SG.Pf.LMK
