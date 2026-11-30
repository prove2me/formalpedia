-- Prove2me | solution 1 for KStar.Ram.split_of_splitsFor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:51:51.404666+00:00
-- url     : https://prove2.me/submissions/26a2f605-b899-4d12-bae7-306ee2edd695

import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_94.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Places
import Theorems.hex_89.hex_ac.Thm_KStar_Ram_conjIn_iff
import Theorems.hex_a5.hex_f7.Thm_KStar_Ram_splitsFor_iff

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
omit [NeZero N] in
private theorem mem_ker_toUnitHom_iff (ψ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    u ∈ (MulChar.toUnitHom ψ).ker ↔ ψ (u : ZMod N) = 1 := by
  rw [MonoidHom.mem_ker, ← Units.val_eq_one, MulChar.coe_toUnitHom]
omit [NeZero N] in
private theorem charKer_le_ker {X : Subgroup (DirichletCharacter ℂ N)}
    {ψ : DirichletCharacter ℂ N} (h : ψ ∈ X) : charKer X ≤ (MulChar.toUnitHom ψ).ker :=
  iInf₂_le (f := fun (φ : DirichletCharacter ℂ N) (_ : φ ∈ X) => (MulChar.toUnitHom φ).ker) ψ h
omit [NeZero N] in
private theorem neg_one_notMem_ker {ψ : DirichletCharacter ℂ N} (o : ψ.Odd) :
    (-1 : (ZMod N)ˣ) ∉ (MulChar.toUnitHom ψ).ker := by
  rw [mem_ker_toUnitHom_iff]
  have h : ψ (-1) = -1 := o
  simp only [Units.val_neg, Units.val_one, h]
  norm_num
omit [NeZero N] in
private theorem not_conjIn_of_trivial {X : Subgroup (DirichletCharacter ℂ N)}
    {ψ : DirichletCharacter ℂ N} (h : ψ ∈ X) (o : ψ.Odd) {D : Subgroup (ZMod N)ˣ}
    (hD : ∀ u ∈ D, ψ (u : ZMod N) = 1) :
    D ⊔ charKer X ≤ (MulChar.toUnitHom ψ).ker ∧ ¬ ConjIn X D := by
  have hle : D ⊔ charKer X ≤ (MulChar.toUnitHom ψ).ker :=
    sup_le (fun u hu => (mem_ker_toUnitHom_iff ψ u).2 (hD u hu)) (charKer_le_ker h)
  exact ⟨hle, fun hc => neg_one_notMem_ker o (hle hc)⟩
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
namespace KStar.Ram
theorem _root_.solution (X : Subgroup (DirichletCharacter ℂ N)) {ch : DirichletCharacter ℂ N}
    (hch : ch ∈ X) (hodd : ch.Odd) (hs : SplitsFor l ch) :
    decompUnits N l ⊔ charKer X ≤ (MulChar.toUnitHom ch).ker ∧ ¬ ConjIn X (decompUnits N l) ∧
      numPlaces l X = 2 * numPlaces l (evenPart X) ∧
      ∀ σ τ : (ZMod N)ˣ, σ⁻¹ * τ ∈ decompUnits N l ⊔ charKer X →
        ch (σ : ZMod N) = ch (τ : ZMod N) := by
  obtain ⟨hle, hc⟩ := not_conjIn_of_trivial hch hodd ((splitsFor_iff l ch).2.1 hs)
  refine ⟨hle, hc, (conjIn_iff l X).1.2 hc, fun σ τ h => ?_⟩
  have h1 := (mem_ker_toUnitHom_iff ch _).1 (hle h)
  have h2 : (τ : ZMod N) = σ * ((σ⁻¹ * τ : (ZMod N)ˣ) : ZMod N) := by
    rw [← Units.val_mul, mul_inv_cancel_left]
  rw [h2, map_mul, h1, mul_one]
end KStar.Ram
