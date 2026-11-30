-- Prove2me | solution 1 for GlobalTheory.EX.Pt.From.isCharED_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:52:34.448131+00:00
-- url     : https://prove2.me/submissions/89a450c2-3d3b-45aa-bd10-3b18ee4fcaa6

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_5b.hex_c9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Analytic
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_isCharH_iff_isCharED
import Theorems.hex_70.hex_ef.Thm_GlobalTheory_EX_isCharH_iff
import Theorems.hex_eb.hex_de.Thm_GlobalTheory_EX_Pt_From_congr_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory NumberField
variable {R : Ranks}
variable {C : FC} {p : Pt C} {H : Host R} {a b : R.A → ℤ} {M : ℕ} {c : Fin M → Fin (R.k - 2) → Bool} {u0 : ℕ}
namespace GlobalTheory.EX
namespace Pt.From
theorem _root_.solution (h : p.From H a b c u0) {N : ℕ} (χ : DirichletCharacter ℂ N) :
    GlobalTheoryTheory.IsCharED p.D χ ↔ IsCharH H χ := by
  rw [← isCharH_iff_isCharED, isCharH_iff, isCharH_iff]
  exact iff_of_eq (h.congr_field fun _ X => X.IsCharE χ)
end Pt.From
end GlobalTheory.EX
