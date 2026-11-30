-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.length_ne_top_of_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:12:05.02813+00:00
-- url     : https://prove2.me/submissions/5974c469-bb0e-46d2-8531-d64789cd4e6c

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {B : Type} [CommRing B] [IsLocalRing B]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution {M : Type} [AddCommGroup M] [Module B M] [Module.Finite B M]
    (h : ∀ b ∈ maximalIdeal B, ∀ y : M, b • y = 0) : Module.length B M ≠ ⊤ := by
  have hM : Module.IsTorsionBySet B M (maximalIdeal B : Set B) := by
    intro y b
    exact h b.1 b.2 y
  let : Module (B ⧸ maximalIdeal B) M := hM.module
  have : IsScalarTower B (B ⧸ maximalIdeal B) M := hM.isScalarTower
  let : Field (B ⧸ maximalIdeal B) := Ideal.Quotient.field _
  have : Module.Finite (B ⧸ maximalIdeal B) M := Module.Finite.of_restrictScalars_finite B _ M
  rw [Module.length_eq_of_surjective (R := B ⧸ maximalIdeal B) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top
end Formalism.MainNotions.V.Pf.V2.Calc
