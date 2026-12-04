-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.eq_sum_of_sub_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:54.210948+00:00
-- url     : https://prove2.me/submissions/0cc8c9db-9b3b-4f3e-adc6-f6058104f2aa

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {R : Type*} [CommRing R]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (A : ℚ_[p] →+* R) (hA : Function.Injective A) (g : R →+* R)
    (hgA : ∀ q, g (A q) = A q) {t : R} (ht : IsUnit t) {χ c : ℚ_[p]} (hgt : g t = A χ * t)
    {y : R} (hy : g y - y = A c * t) {n : ℕ} (f κ : Fin n → ℚ_[p]) (L : Fin n → R)
    (hgL : ∀ i, g (L i) = L i + A (κ i) * t) {l : ℚ_[p]}
    (hl : y - ∑ i, A (f i) * L i = A l * t) : c = ∑ i, f i * κ i + l * (χ - 1) := by
  have h1 : g (y - ∑ i, A (f i) * L i) - (y - ∑ i, A (f i) * L i) =
      A (c - ∑ i, f i * κ i) * t := by
    have e : ∀ i, g (A (f i) * L i) = A (f i) * L i + A (f i * κ i) * t := fun i => by
      rw [map_mul, hgA, hgL, map_mul]; ring
    rw [map_sub g, map_sum g, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, map_sub A,
      map_sum A, sub_mul, Finset.sum_mul]
    linear_combination hy
  have h2 : g (y - ∑ i, A (f i) * L i) - (y - ∑ i, A (f i) * L i) = A (l * (χ - 1)) * t := by
    rw [hl, map_mul, hgA, hgt, map_mul, map_sub, map_one]
    ring
  have h3 : A ((c - ∑ i, f i * κ i) - l * (χ - 1)) * t = 0 := by
    rw [map_sub]
    linear_combination h1.symm.trans h2
  have h4 := ht.mul_left_eq_zero.1 h3
  rw [← map_zero A] at h4
  linear_combination hA h4
end GroundTheory.PAdicHodge.ACris
