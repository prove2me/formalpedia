-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.blocks_eq_of_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:29:38.962122+00:00
-- url     : https://prove2.me/submissions/fa52291d-2308-436d-ae5d-8101c70c406c

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Theorems.hex_ca.hex_38.Thm_GroundTheory_Automorphic_Parabolic_card_image_le_of_imp
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {w w' : Equiv.Perm (Fin n)}
    (hinc : ∀ a b, β (w a) = β (w b) → δ a = δ b)
    (h' : ∀ a b, δ a = δ b ↔ β (w' a) = β (w' b)) :
    ∀ a b, δ a = δ b ↔ β (w a) = β (w b) := by
  classical
  have himage : ∀ v : Equiv.Perm (Fin n),
      Finset.univ.image (β ∘ v) = Finset.univ.image β := fun v => by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨v a, ha⟩, fun ⟨a, ha⟩ => ⟨v⁻¹ a, by simpa using ha⟩⟩
  have hcard : (Finset.univ.image (β ∘ w)).card ≤ (Finset.univ.image δ).card := by
    rw [himage w, ← himage w']
    exact card_image_le_of_imp fun a b hab => (h' a b).1 hab

  let φ : ℕ → ℕ := fun x => if hx : ∃ a, β (w a) = x then δ hx.choose else 0
  have hφ : ∀ a, φ (β (w a)) = δ a := fun a => by
    have hx : ∃ b, β (w b) = β (w a) := ⟨a, rfl⟩
    simp only [φ, dif_pos hx]
    exact hinc _ _ hx.choose_spec
  have hmaps : Set.MapsTo φ (Finset.univ.image (β ∘ w) : Finset ℕ) (Finset.univ.image δ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨a, -, rfl⟩ := hx
    rw [Function.comp_apply, hφ]
    simp
  have hsurj : Set.SurjOn φ (Finset.univ.image (β ∘ w) : Finset ℕ) (Finset.univ.image δ) := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨a, -, rfl⟩ := hy
    exact ⟨β (w a), by simp, hφ a⟩
  have hinj := Finset.injOn_of_surjOn_of_card_le φ hmaps hsurj hcard
  intro a b
  refine ⟨fun hab => ?_, hinc a b⟩
  have ha : β (w a) ∈ (Finset.univ.image (β ∘ w) : Finset ℕ) := by simp
  have hb : β (w b) ∈ (Finset.univ.image (β ∘ w) : Finset ℕ) := by simp
  exact hinj ha hb (by rw [hφ, hφ, hab])
end GroundTheory.Automorphic.Parabolic
