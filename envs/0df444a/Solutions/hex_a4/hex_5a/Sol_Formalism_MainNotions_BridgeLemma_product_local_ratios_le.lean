-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.product_local_ratios_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:54:54.618345+00:00
-- url     : https://prove2.me/submissions/7cb71736-fddb-452b-991c-9833e86f8fa9

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_6b.hex_08.Thm_Formalism_MainNotions_BridgeLemma_szf_prodAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ} (F : TfFacts D large₂ C' Cl Cu C0)
    (hA : UnitaryVolumeMass.cTvA D) (u u' : D.what₂.Word) : ∏ τ, tV D u u' τ ≤ C0 * Real.exp 9 := by
  have h1 := szf_prodAbs F hA u
  have h2 := szf_prodAbs F hA u'
  have hle : ∀ τ, tV D u u' τ ≤ Real.sqrt |Tcrit D u τ / Tr D u| * Real.sqrt |Tcrit D u' τ / Tr D u'| := by
    intro τ
    unfold tV
    rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul]
    refine Real.sqrt_le_sqrt ?_
    have : Tcrit D u τ * Tcrit D u' τ / (Tr D u * Tr D u') = Tcrit D u τ / Tr D u * (Tcrit D u' τ / Tr D u') := by
      rw [div_mul_div_comm]
    rw [this]
    exact le_abs_self _
  calc ∏ τ, tV D u u' τ ≤ ∏ τ, (Real.sqrt |Tcrit D u τ / Tr D u| * Real.sqrt |Tcrit D u' τ / Tr D u'|) :=
        Finset.prod_le_prod (fun τ _ => Real.sqrt_nonneg _) (fun τ _ => hle τ)
    _ = Real.sqrt (∏ τ, |Tcrit D u τ / Tr D u|) * Real.sqrt (∏ τ, |Tcrit D u' τ / Tr D u'|) := by
        rw [Finset.prod_mul_distrib]
        congr 1 <;>
        · rw [Real.sqrt_eq_rpow, ← Real.finsetProd_rpow _ _ (fun τ _ => abs_nonneg _)]
          exact Finset.prod_congr rfl (fun τ _ => by rw [Real.sqrt_eq_rpow])
    _ ≤ Real.sqrt (C0 * Real.exp 9) * Real.sqrt (C0 * Real.exp 9) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = C0 * Real.exp 9 := Real.mul_self_sqrt (by have := F.hC0; positivity)
end Formalism.MainNotions.BridgeLemma
