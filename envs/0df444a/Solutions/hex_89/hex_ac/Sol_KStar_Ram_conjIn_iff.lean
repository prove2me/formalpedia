-- Prove2me | solution 1 for KStar.Ram.conjIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:44:54.376133+00:00
-- url     : https://prove2.me/submissions/cd1ba55e-70fb-4334-b40f-fd8b2b122da1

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
private lemma relIndex_sup_zpowers_of_mem {G : Type*} [CommGroup G] (A : Subgroup G) (c : G)
    (h : c ∈ A) : A.relIndex (A ⊔ Subgroup.zpowers c) = 1 := by
  rw [Subgroup.relIndex_eq_one]
  exact sup_le le_rfl ((Subgroup.zpowers_le).2 h)
private lemma relIndex_sup_zpowers_of_notMem {G : Type*} [CommGroup G] (A : Subgroup G) (c : G)
    (hc : c * c = 1) (h : c ∉ A) : A.relIndex (A ⊔ Subgroup.zpowers c) = 2 := by
  rw [Subgroup.relIndex_sup_left, Subgroup.relIndex_eq_two_iff_exists_notMem_and]
  refine ⟨c, Subgroup.mem_zpowers c, h, ?_⟩
  rintro b ⟨k, rfl⟩
  have h2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two, hc]
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · right
    simp only [zpow_mul, h2, one_zpow]
    exact A.one_mem
  · left
    simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one, hc]
    exact A.one_mem
omit [NeZero N] in
private lemma mem_charKer_iff' (X : Subgroup (DirichletCharacter ℂ N)) (u : (ZMod N)ˣ) :
    u ∈ charKer X ↔ ∀ ψ ∈ X, ψ (u : ZMod N) = 1 := by
  unfold charKer
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom,
    Units.val_one]
private lemma charKer_evenPart' (X : Subgroup (DirichletCharacter ℂ N)) :
    charKer (evenPart X) = charKer X ⊔ Subgroup.zpowers (-1) := by
  have key : evenPart X =
      annihilator ℂ ((charKer X ⊔ Subgroup.zpowers (-1) : Subgroup (ZMod N)ˣ) : Set (ZMod N)ˣ) := by
    ext ψ
    have h1 : ψ ∈ X ↔ charKer X ≤ (MulChar.toUnitHom ψ).ker := by
      conv_lhs => rw [← (annihilator_charKer X ⊥).1]
      rw [mem_annihilator_iff]
      refine forall_congr' fun u => ?_
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom,
        Units.val_one]
    have h2 : ∀ K : Subgroup (ZMod N)ˣ, ψ ∈ annihilator ℂ (K : Set (ZMod N)ˣ) ↔
        K ≤ (MulChar.toUnitHom ψ).ker := by
      intro K
      rw [mem_annihilator_iff]
      refine forall_congr' fun u => ?_
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom,
        Units.val_one]
    unfold evenPart
    rw [h2, sup_le_iff, Subgroup.mem_inf, h1, Subgroup.zpowers_le, mem_annihilator_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    simp only [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
  rw [key]
  exact (annihilator_charKer X _).2.1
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
    (numPlaces l X = 2 * numPlaces l (evenPart X) ↔ ¬ ConjIn X (decompUnits N l)) ∧
      ((∃ ψ ∈ X, ψ.Odd) →
        (ramIdx l X = ramIdx l (evenPart X) ↔ ¬ ConjIn X (inertiaUnits N l))) := by
  have hc : (-1 : (ZMod N)ˣ) * (-1) = 1 := by simp
  constructor
  · unfold numPlaces ConjIn
    rw [charKer_evenPart', ← sup_assoc]
    set A := decompUnits N l ⊔ charKer X
    have h1 := Subgroup.relIndex_mul_index (le_sup_left : A ≤ A ⊔ Subgroup.zpowers (-1))
    have h0 : (A ⊔ Subgroup.zpowers (-1)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    by_cases h : (-1 : (ZMod N)ˣ) ∈ A
    · rw [relIndex_sup_zpowers_of_mem A _ h] at h1
      simp only [h, not_true_eq_false, iff_false]
      omega
    · rw [relIndex_sup_zpowers_of_notMem A _ hc h] at h1
      simp only [h, not_false_eq_true, iff_true]
      omega
  · rintro ⟨ψ, hψ, hodd⟩
    have hH : (-1 : (ZMod N)ˣ) ∉ charKer X := by
      intro h
      have := (mem_charKer_iff' X _).1 h ψ hψ
      refine ψ.not_even_and_odd ⟨?_, hodd⟩
      simpa [DirichletCharacter.Even] using this
    unfold ConjIn
    rw [ramIdx_eq_relIndex', ramIdx_eq_relIndex', charKer_evenPart', ← sup_assoc]
    set H := charKer X
    set A := inertiaUnits N l ⊔ H with hA
    have hHA : H ≤ A := le_sup_right
    have h1 := Subgroup.relIndex_mul_relIndex H A (A ⊔ Subgroup.zpowers (-1)) hHA le_sup_left
    have h2 := Subgroup.relIndex_mul_relIndex H (H ⊔ Subgroup.zpowers (-1))
      (A ⊔ Subgroup.zpowers (-1)) le_sup_left (sup_le_sup_right hHA _)
    rw [relIndex_sup_zpowers_of_notMem H _ hc hH] at h2
    have h0 : (H ⊔ Subgroup.zpowers (-1)).relIndex (A ⊔ Subgroup.zpowers (-1)) ≠ 0 :=
      Subgroup.index_ne_zero_of_finite
    by_cases h : (-1 : (ZMod N)ˣ) ∈ A
    · rw [relIndex_sup_zpowers_of_mem A _ h] at h1
      simp only [h, not_true_eq_false, iff_false]
      omega
    · rw [relIndex_sup_zpowers_of_notMem A _ hc h] at h1
      simp only [h, not_false_eq_true, iff_true]
      omega
end KStar.Ram
