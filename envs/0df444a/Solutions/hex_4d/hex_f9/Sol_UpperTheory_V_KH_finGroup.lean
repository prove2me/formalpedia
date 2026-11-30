-- Prove2me | solution 1 for UpperTheory.V.KH.finGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:17:35.578353+00:00
-- url     : https://prove2.me/submissions/3de4d18b-d5af-47ab-813c-57b77f320d8b

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_d5.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Subquot
import Definitions.hex_87.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_ImportsAlt
import Definitions.hex_ac.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FinGroup
import Theorems.hex_99.hex_52.Thm_UpperTheory_V_KH_kill
import Theorems.hex_da.hex_16.Thm_UpperTheory_V_KH_subquot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH
namespace UpperTheory.V.KH
theorem _root_.solution :
    ∀ (S : Type) [Group S] [Finite S] (j : ℕ),
      CardLe (HZ S (j + 1)) (Nat.card S ^ (Nat.card S ^ (j + 1))) := by
  intro S _ _ j
  have hi : Function.Injective (groupHomology.iCycles (Rep.trivial ℤ S ℤ) (j + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hq : Function.Surjective (groupHomology.π (Rep.trivial ℤ S ℤ) (j + 1)).hom :=
    fun x => groupHomology_induction_on x fun y => ⟨y, rfl⟩
  have h := subquot (Fin (j + 1) → S) (groupHomology.cycles (Rep.trivial ℤ S ℤ) (j + 1))
    (HZ S (j + 1)) (groupHomology.iCycles (Rep.trivial ℤ S ℤ) (j + 1)).hom.toAddMonoidHom
    (groupHomology.π (Rep.trivial ℤ S ℤ) (j + 1)).hom.toAddMonoidHom (Nat.card S)
    Nat.card_pos hi hq (kill S j)
  rwa [Nat.card_fun, Nat.card_fin] at h
end UpperTheory.V.KH
