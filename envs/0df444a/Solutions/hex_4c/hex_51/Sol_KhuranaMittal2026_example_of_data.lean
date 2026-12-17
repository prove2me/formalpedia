-- Prove2me | solution 1 for KhuranaMittal2026.example_of_data
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:27:15.0962+00:00
-- url     : https://prove2.me/submissions/e4e7c8db-a284-480b-a7cd-1b5b5db1e659

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib
namespace KhuranaMittal2026

theorem _root_.solution (A K : Type) [CommRing A] [CommRing K] [Nontrivial K] [Algebra A K]
    (δ₁ δ₂ : Derivation ℤ A K) (hinj : Function.Injective (algebraMap A K)) (hA : StableRangeOne A)
    (hkill : ∀ u : A, IsUnit u → δ₁ u = 0 ∧ δ₂ u = 0) (x y : A) (h1x : δ₁ x = 1)
    (h2x : δ₂ x = 0) (h1y : δ₁ y = 0) (h2y : δ₂ y = 1) :
    ∃ (R : Type) (_ : Ring R), UnitCentral R ∧ StableRangeOne R ∧ ∃ a b : R, a * b ≠ b * a := by
  have hnc : ∃ X Y : Tring δ₁ δ₂, X * Y ≠ Y * X := by
    refine ⟨⟨tmat δ₁ δ₂ x 0, x, 0, rfl⟩, ⟨tmat δ₁ δ₂ y 0, y, 0, rfl⟩, ?_⟩
    intro h
    have h2 := congrArg (fun M : Tring δ₁ δ₂ => (M : Matrix (Fin 3) (Fin 3) K) 0 2) h
    simp only [MulMemClass.coe_mul, tmat_mul] at h2
    simp [tmat, h1x, h2x, h1y, h2y] at h2
  have huc : UnitCentral (Tring δ₁ δ₂) := by
    intro u hu x
    rcases u with ⟨_, a, m, rfl⟩
    rcases x with ⟨_, c, p, rfl⟩
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    rcases v with ⟨_, b, n, rfl⟩
    have hab : a * b = 1 := by
      have := congrArg (fun M : Tring δ₁ δ₂ => (M : Matrix (Fin 3) (Fin 3) K) 0 0) hv
      simp only [MulMemClass.coe_mul, tmat_mul, OneMemClass.coe_one] at this
      apply hinj
      simpa [tmat] using this
    obtain ⟨h1, h2⟩ := hkill a (isUnit_iff_exists_inv.mpr ⟨b, hab⟩)
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, tmat_mul]
    rw [h1, h2, mul_comm a c]
    congr 1
    ring
  have hsr : StableRangeOne (Tring δ₁ δ₂) := by
    have hunit : ∀ (u : A) (m : K), IsUnit u → ∀ h : tmat δ₁ δ₂ u m ∈ Tring δ₁ δ₂,
        IsUnit (⟨tmat δ₁ δ₂ u m, h⟩ : Tring δ₁ δ₂) := by
      intro u m hu h
      obtain ⟨v, huv⟩ := hu.exists_right_inv
      have hvu : v * u = 1 := by rw [mul_comm]; exact huv
      have hv : IsUnit v := isUnit_iff_exists_inv.mpr ⟨u, hvu⟩
      obtain ⟨h1u, h2u⟩ := hkill u hu
      obtain ⟨h1v, h2v⟩ := hkill v hv
      have hK : algebraMap A K u * algebraMap A K v = 1 := by rw [← map_mul, huv, map_one]
      refine ⟨⟨⟨tmat δ₁ δ₂ u m, h⟩, ⟨tmat δ₁ δ₂ v (-(m * algebraMap A K v * algebraMap A K v)), v, _, rfl⟩, ?_, ?_⟩, rfl⟩
      · apply Subtype.ext
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one, tmat_mul]
        rw [huv, h1u, ← tmat_one δ₁ δ₂]
        congr 1
        linear_combination (-(m * algebraMap A K v)) * hK
      · apply Subtype.ext
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one, tmat_mul]
        rw [hvu, h1v, ← tmat_one δ₁ δ₂]
        congr 1
        linear_combination (-(m * algebraMap A K v)) * hK
    rintro ⟨_, a, m, rfl⟩ ⟨_, b, n, rfl⟩ ⟨⟨_, r, p, rfl⟩, ⟨_, s, q, rfl⟩, h⟩
    have h00 := congrArg (fun M : Tring δ₁ δ₂ => (M : Matrix (Fin 3) (Fin 3) K) 0 0) h
    simp only [AddMemClass.coe_add, MulMemClass.coe_mul, OneMemClass.coe_one, tmat_mul, tmat_add] at h00
    have hrs : a * r + b * s = 1 := by
      apply hinj
      simpa [tmat] using h00
    obtain ⟨c, hc⟩ := hA a b ⟨r, s, hrs⟩
    refine ⟨⟨tmat δ₁ δ₂ c 0, c, 0, rfl⟩, ?_⟩
    have e : ((⟨tmat δ₁ δ₂ a m, a, m, rfl⟩ : Tring δ₁ δ₂) + ⟨tmat δ₁ δ₂ b n, b, n, rfl⟩ * ⟨tmat δ₁ δ₂ c 0, c, 0, rfl⟩)
        = ⟨tmat δ₁ δ₂ (a + b * c) (m + (algebraMap A K b * 0 + δ₁ b * δ₂ c + n * algebraMap A K c)),
            _, _, rfl⟩ := by
      apply Subtype.ext
      simp only [AddMemClass.coe_add, MulMemClass.coe_mul, tmat_mul, tmat_add]
    rw [e]
    exact hunit _ _ hc _
  obtain ⟨X, Y, h⟩ := hnc
  exact ⟨Tring δ₁ δ₂, inferInstance, huc, hsr, X, Y, h⟩

end KhuranaMittal2026

