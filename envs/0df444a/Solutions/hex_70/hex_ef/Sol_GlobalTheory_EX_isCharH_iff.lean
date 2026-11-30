-- Prove2me | solution 1 for GlobalTheory.EX.isCharH_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:07:09.311049+00:00
-- url     : https://prove2.me/submissions/8bc678b9-37a1-46ca-8b5b-2e3fef69e709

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
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1b.hex_8d.Thm_Formalism_HC_HostRaw_dir_unit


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
namespace GlobalTheory.EX
theorem _root_.solution (H : Host R) {N : ℕ} (χ : DirichletCharacter ℂ N) : IsCharH H χ ↔ H.IsCharE χ := by
  have key : ∀ (ψ : R.GG →* ℂˣ) (a : ℕ) (h : a.Coprime H.condN),
      H.dirAt ψ a = ((ψ (H.art (ZMod.unitOfCoprime a h)) : ℂˣ) : ℂ) := fun ψ a h => by
    rw [← H.dir_unit ψ (ZMod.unitOfCoprime a h), ZMod.coe_unitOfCoprime]
    rfl
  constructor
  · rintro ⟨h1, ψ, h2⟩
    exact ⟨ψ, h1, fun a ha => (h2 a ha).trans (key ψ a ha).symm⟩
  · rintro ⟨ψ, h1, h2⟩
    exact ⟨h1, ψ, fun a ha => (h2 a ha).trans (key ψ a ha)⟩
end GlobalTheory.EX
