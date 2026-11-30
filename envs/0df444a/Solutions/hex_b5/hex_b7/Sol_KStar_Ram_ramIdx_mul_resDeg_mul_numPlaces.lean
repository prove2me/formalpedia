-- Prove2me | solution 1 for KStar.Ram.ramIdx_mul_resDeg_mul_numPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:44:50.849136+00:00
-- url     : https://prove2.me/submissions/e5c7ed4c-40ff-467e-873b-a232612c2162

import Definitions.hex_de.hex_e0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_IsImagQuad
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
import Theorems.hex_75.hex_54.Thm_KStar_Ram_annihilator_charKer
import Theorems.hex_5f.hex_cb.Thm_KStar_Ram_ramIdx_eq_ramIdxUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
private lemma inertia_le_decomp : inertiaUnits N l ≤ decompUnits N l := by
  intro u hu
  unfold inertiaUnits at hu
  unfold decompUnits
  rw [MonoidHom.mem_ker] at hu
  rw [Subgroup.mem_comap, hu]
  exact Subgroup.one_mem _
private lemma ramIdx_eq_relIndex' (X : Subgroup (DirichletCharacter ℂ N)) :
    ramIdx l X = (charKer X).relIndex (inertiaUnits N l ⊔ charKer X) := by
  rw [ramIdx_eq_ramIdxUnits, ramIdxUnits, ← Subgroup.relIndex_ker, QuotientGroup.ker_mk',
    Subgroup.relIndex_sup_right]
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
namespace KStar.Ram
theorem _root_.solution (X : Subgroup (DirichletCharacter ℂ N)) :
    ramIdx l X * resDeg l X * numPlaces l X = Nat.card X := by
  have h : inertiaUnits N l ⊔ charKer X ≤ decompUnits N l ⊔ charKer X :=
    sup_le_sup_right (inertia_le_decomp l) _
  rw [ramIdx_eq_relIndex', resDeg, numPlaces,
    Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right h,
    Subgroup.relIndex_mul_index le_sup_right, (annihilator_charKer X ⊥).2.2]
end KStar.Ram
