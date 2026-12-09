-- Prove2me | solution 1 for RamanujanPetersson.IntersectC.inum_comap_eq_degree_mul_and_inum_pos
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:13:32.458752+00:00
-- url     : https://prove2.me/submissions/2940ff5f-674f-4c2f-a66f-4d6e667adcbe

import Mathlib
import Definitions.hex_24.hex_c1.Def_RPLib_S4_CDPack53

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
    [IsProper A.hom] [IsIntegral A.left] (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g) :
    (∀ (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤) (φ : A ⟶ A) [IsMonHom φ]
        (hD' : ∀ i, ((D i).comap φ.left).support ≠ ⊤),
        inum A g hdim (fun i => (D i).comap φ.left) hD' = degree φ.left * inum A g hdim D hD) ∧
      ((∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x)) →
        (∃ x : A.left, (g : ℕ∞) ≤ Order.height x) →
        ∀ (D : AlgebraicCycle A.left ℤ), D ∈ weilDivisors A.left →
        ∀ (hE : (effI D).support ≠ ⊤),
        (∀ b b' : 𝟙_ (Over (Spec (.of k))) ⟶ A, b ≠ b' → ∃ a,
          pt A (b * a) ∈ ((effI D).support : Set A.left) ∧
            pt A (b' * a) ∉ ((effI D).support : Set A.left)) →
        0 < inum A g hdim (fun _ => effI D) (fun _ => hE)) := by
  exact ⟨fun D hD φ _ hD' => RamanujanPetersson.IntersectC.inum_comap A g hdim D hD φ hD',
    fun hufd hg D hW hE hsep => RamanujanPetersson.IntersectC.inum_pos A hufd hdim hg hW hE hsep⟩
