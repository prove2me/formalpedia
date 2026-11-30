-- Prove2me | solution 1 for KStar.Ram.ramIdx_eq_ramIdxUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:36:16.228409+00:00
-- url     : https://prove2.me/submissions/7d520374-9f74-4d7e-8406-3e7dc48e7358

import Definitions.hex_b8.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ConductorLocalPartDvdIff
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Theorems.hex_75.hex_54.Thm_KStar_Ram_annihilator_charKer
import Theorems.hex_7f.hex_1d.Thm_KStar_Ram_localPart_eq_one_iff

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
private theorem annihilator_eq_iso (H : Subgroup (ZMod N)ˣ) :
    annihilator ℂ (H : Set (ZMod N)ˣ) =
      (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod N) ℂ H).ofDual := by
  ext χ
  simp [mem_annihilator_iff]
private theorem card_annihilator_eq (H : Subgroup (ZMod N)ˣ) :
    Nat.card (annihilator ℂ (H : Set (ZMod N)ˣ)) = H.index := by
  rw [annihilator_eq_iso, MulChar.card_subgroupOrderIsoSubgroupMulChar]
  rfl
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
namespace KStar.Ram
theorem _root_.solution (X : Subgroup (DirichletCharacter ℂ N)) :
    ramIdx l X = ramIdxUnits l (charKer X) := by
  obtain ⟨h1, -, h3⟩ := annihilator_charKer X ⊥
  have hk : (localPart N l).ker ⊓ X =
      annihilator ℂ ((inertiaUnits N l ⊔ charKer X : Subgroup (ZMod N)ˣ) : Set (ZMod N)ˣ) := by
    rw [annihilator_eq_iso, OrderIso.map_sup, ofDual_sup, ← annihilator_eq_iso,
      ← annihilator_eq_iso, h1]
    congr 1
    ext ψ
    rw [MonoidHom.mem_ker, (localPart_eq_one_iff l ψ).1, mem_annihilator_iff]
    rfl
  have hc : Nat.card ((localPart N l).ker ⊓ X : Subgroup _) =
      (inertiaUnits N l ⊔ charKer X).index := by
    rw [hk, card_annihilator_eq]
  have e1 : Nat.card ((localPart N l).ker ⊓ X : Subgroup _) * ramIdx l X = Nat.card X := by
    unfold ramIdx
    rw [← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_right, Subgroup.relIndex,
      ← Subgroup.card_mul_index (((localPart N l).ker ⊓ X).subgroupOf X),
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv]
  have e2 : ramIdxUnits l (charKer X) * (inertiaUnits N l ⊔ charKer X).index =
      (charKer X).index := by
    unfold ramIdxUnits
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk', ← Subgroup.relIndex_sup_right,
      Subgroup.relIndex_mul_index le_sup_right]
  have hpos : 0 < (inertiaUnits N l ⊔ charKer X).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [mul_comm _ (ramIdxUnits _ _), e2, ← hc, e1, h3]
end KStar.Ram
