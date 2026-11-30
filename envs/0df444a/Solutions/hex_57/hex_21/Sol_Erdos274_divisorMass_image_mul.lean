-- Prove2me | solution 1 for Erdos274.divisorMass_image_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:06.062061+00:00
-- url     : https://prove2.me/submissions/35161f66-cba0-4672-8580-7495c0143fb9

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_0c.hex_df.Thm_Erdos274_divisorMass_insert_add_image_gcd
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.mass_empty
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_singleton
section
@[expose] public section
namespace Erdos274
open Finset
private lemma divisorMass_image_mul_aux {k : ℕ} (hk : k ≠ 0) :
    ∀ n (R : Finset ℕ), R.card ≤ n → (∀ r ∈ R, r ≠ 0) →
      divisorMass (R.image (k * ·)) = k * divisorMass R := by
  classical
  intro n
  induction n with
  | zero =>
      intro R hcard _
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)]
      simp
  | succ n ih =>
      intro R hcard hR
      rcases R.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
      · simp
      set R' := R.erase m with hR'_def
      have hinsert : R = insert m R' := (Finset.insert_erase hm).symm
      have hcard' : R'.card ≤ n := by
        have h1 : R.card = R'.card + 1 :=
          (Finset.card_erase_add_one hm).symm
        omega
      have hR'0 : ∀ r ∈ R', r ≠ 0 := fun r hr ↦ hR r (Finset.erase_subset _ _ hr)
      have hm0 : m ≠ 0 := hR m hm
      -- The three smaller families the induction consumes.
      have hgcd0 : ∀ r ∈ R'.image (Nat.gcd m), r ≠ 0 := by
        rintro r hr
        obtain ⟨r', -, rfl⟩ := Finset.mem_image.mp hr
        exact Nat.gcd_ne_zero_left hm0
      have hgcdcard : (R'.image (Nat.gcd m)).card ≤ n :=
        le_trans Finset.card_image_le hcard'
      have hkR'0 : ∀ r ∈ R'.image (k * ·), r ≠ 0 := by
        rintro r hr
        obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
        exact Nat.mul_ne_zero hk (hR'0 r' hr')
      -- The gcd family commutes with scaling.
      have hgcd_image : (R'.image (k * ·)).image (Nat.gcd (k * m)) =
          (R'.image (Nat.gcd m)).image (k * ·) := by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun r _ ↦ Nat.gcd_mul_left k m r
      -- Insert identities at the unscaled and scaled levels.
      have h1 := divisorMass_insert_add_image_gcd hm0 hR'0
      have h2 := divisorMass_insert_add_image_gcd
        (Nat.mul_ne_zero hk hm0) hkR'0
      rw [hgcd_image, ih _ hcard' hR'0, ih _ hgcdcard hgcd0] at h2
      -- Combine: multiply the unscaled identity by `k` and cancel.
      have h1k : k * divisorMass (insert m R') +
          k * divisorMass (R'.image (Nat.gcd m)) =
            k * m + k * divisorMass R' := by
        have := congrArg (k * ·) h1
        simpa [mul_add] using this
      rw [hinsert, Finset.image_insert]
      omega
variable {κ : Type*} [Fintype κ]
end Erdos274
end
end

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {k : ℕ} (hk : k ≠ 0) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r ≠ 0) :
    divisorMass (R.image (k * ·)) = k * divisorMass R :=
  divisorMass_image_mul_aux hk R.card R le_rfl hR
end Erdos274
