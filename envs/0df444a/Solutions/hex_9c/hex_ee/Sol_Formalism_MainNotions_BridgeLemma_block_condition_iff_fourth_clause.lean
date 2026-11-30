-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.block_condition_iff_fourth_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:03:55.310705+00:00
-- url     : https://prove2.me/submissions/85e21068-f77e-46b7-a5bd-293f1dd5c196

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_16.hex_9a.Thm_Formalism_MainNotions_BridgeLemma_isDiffGen_of_agree
import Theorems.hex_4d.hex_85.Thm_Formalism_MainNotions_BridgeLemma_G3lat_of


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
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (h6 : adm6 D) (h7 : adm7 D) (m s : ℕ) : G3blk δ M m s ↔ LocalModelsAtRemainingPrimes δ M m s := by
  constructor
  · intro h; exact h.2.2.2
  · intro h
    have h1 := G3lat_of δ M hA (isDiffGen_of_agree δ M hA h6 h7) (nu D.R.rS (m + 1) (m + s)) s
    exact ⟨h1.1, h1.2.1, h1.2.2, h⟩
end Formalism.MainNotions.BridgeLemma
