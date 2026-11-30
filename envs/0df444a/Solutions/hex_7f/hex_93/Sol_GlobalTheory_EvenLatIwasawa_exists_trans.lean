-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.exists_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:52.92252+00:00
-- url     : https://prove2.me/submissions/408f9aaa-0330-464b-8be6-8ba251ca27a5

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_9b.hex_3d.Thm_GlobalTheory_EvenLatIwasawa_hform_add_right
import Theorems.hex_10.hex_30.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_right
import Theorems.hex_ee.hex_81.Thm_GlobalTheory_EvenLatIwasawa_hform_add_left
import Theorems.hex_d0.hex_f8.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_left
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_EvenLatIwasawa_hform_swap
import Theorems.hex_af.hex_08.Thm_GlobalTheory_EvenLatIwasawa_hform_unitary
import Theorems.hex_e8.hex_31.Thm_P2M_GlobalTheory_EvenLatIwasawa_smul_mem__24ae9caf18c8
import Theorems.hex_10.hex_96.Thm_GlobalTheory_EvenLatIwasawa_exists_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
variable {R : Subring A} {L : Submodule R (Fin n → A)}
namespace GlobalTheory.EvenLatIwasawa
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (hR : ∀ a ∈ R, σ a ∈ R)
    (hQ : ∀ p ∈ R, ∀ q ∈ R, ∃ s ∈ R, ∃ t ∈ R, ∃ d ∈ R, ∃ d' ∈ R, (s + t * p) * d = 1 ∧ (s * q + t) * d' = 1)
    (hS : ∀ c ∈ R, ∃ e ∈ R, ∃ d ∈ R, e * e = e ∧ e * c * d = e ∧
      ∀ m ∈ R, ∀ m' ∈ R, m * m' = 1 → ∀ a ∈ R, ∃ d' ∈ R, (m + (1 - e) * c * a) * d' = 1)
    (hL : ∀ u ∈ L, ∀ v ∈ L, hform σ J u v ∈ R) (hE : ∀ u ∈ L, ∃ b ∈ R, hform σ J u u = b + σ b)
    {x x' y y' : Fin n → A} (hx : x ∈ L) (hx' : x' ∈ L) (hy : y ∈ L) (hy' : y' ∈ L)
    (hxx : hform σ J x x = 0) (hxx' : hform σ J x' x' = 0) (hxy : hform σ J x y = 1) (hxy' : hform σ J x' y' = 1) :
    ∃ k ∈ UJ σ J ⊓ stabGL L, k.1 *ᵥ x = x' := by
  obtain ⟨e, he, d, hd, hee, hecd, hjac⟩ := hS _ (hL x' hx' x hx)
  set c := hform σ J x' x with hc
  have hee' : σ e * σ e = σ e := by rw [← map_mul, hee]
  have hη : e * σ e ∈ R := mul_mem he (hR e he)
  have hση : σ (e * σ e) = e * σ e := by rw [map_mul, hσ, mul_comm]
  have hηη : e * σ e * (e * σ e) = e * σ e := by linear_combination (σ e * σ e) * hee + e * hee'
  set η := e * σ e with hηd
  obtain ⟨k₁, hk₁, e₁⟩ := exists_move hσ hJ hR hL hx hx' hxx hxx' hη hd hηη hση (by linear_combination σ e * hecd)
  obtain ⟨s, hs, t, ht, m', hm', q', hq', hm, hq⟩ := hQ _ (hL x hx y' hy') _ (hL x' hx' y hy)
  set z₀ := s • y + t • y' with hz₀
  have hz₀L : z₀ ∈ L := add_mem (smul_mem' hs hy) (smul_mem' ht hy')
  have h1 : hform σ J x z₀ * m' = 1 := by rw [hz₀, hform_add_right, hform_smul_right, hform_smul_right, hxy, mul_one, hm]
  have h2 : hform σ J x' z₀ * q' = 1 := by rw [hz₀, hform_add_right, hform_smul_right, hform_smul_right, hxy', mul_one, hq]
  obtain ⟨b, hb, hbb⟩ := hE z₀ hz₀L
  set a := -(b + σ e * σ b) * σ m' with ha
  have haR : a ∈ R := mul_mem (neg_mem (add_mem hb (mul_mem (hR e he) (hR b hb)))) (hR _ hm')
  obtain ⟨d', hd', hdd'⟩ := hjac _ (hL x' hx' z₀ hz₀L) q' hq' h2 a haR
  have h1η : 1 - η ∈ R := sub_mem (one_mem _) hη
  have hσ1 : σ (1 - η) = 1 - η := by rw [map_sub, map_one, hση]
  have h11 : (1 - η) * (1 - η) = 1 - η := by linear_combination hηη
  set z := (1 - η) • (z₀ + ((1 - e) * a) • x) with hz
  have hzL : z ∈ L := smul_mem' h1η (add_mem hz₀L (smul_mem' (mul_mem (sub_mem (one_mem _) he) haR) hx))
  have h1' : hform σ J z₀ x * σ m' = 1 := by rw [hform_swap hσ hJ x z₀, ← map_mul, h1, map_one]
  have hzz : hform σ J z z = 0 := by
    simp only [hz, hform_add_left, hform_add_right, hform_smul_left, hform_smul_right, hσ1, hxx, hbb, ha, map_mul, map_sub,
      map_one, map_neg, map_add, hσ]
    rw [hηd] at *
    linear_combination (-(1 - e * σ e) * (1 - e * σ e) * (1 - e) * (b + σ e * σ b)) * h1' +
      (-(1 - e * σ e) * (1 - e * σ e) * (1 - σ e) * (σ b + e * b)) * h1 + ((1 - e * σ e) * (-(b + σ b))) * hηη
  have hx₁ : k₁.1 *ᵥ x ∈ L := (hk₁.2 x).1 hx
  obtain ⟨k₂, hk₂, e₂⟩ := exists_move hσ hJ hR hL hx₁ hzL (by rw [hform_unitary hk₁.1, hxx]) hzz h1η (hR _ hm') h11 hσ1 (by
    simp only [e₁, hz, hform_add_left, hform_add_right, hform_smul_left, hform_smul_right, hσ1, hxx]
    linear_combination (1 - η) ^ 3 * h1' + ((1 - η) * (- σ m' * (hform σ J z₀ x' + σ ((1 - e) * a) * hform σ J x x')) + (2 - η)) * hηη)
  have hx₂ : k₂.1 *ᵥ (k₁.1 *ᵥ x) ∈ L := (hk₂.2 _).1 hx₁
  obtain ⟨k₃, hk₃, e₃⟩ := exists_move hσ hJ hR hL hx₂ hx' (by rw [hform_unitary hk₂.1, hform_unitary hk₁.1, hxx]) hxx' h1η hd'
    h11 hσ1 (by
    rw [e₂, e₁]
    simp only [hz, hform_add_right, hform_smul_right, hxx', ← hc]
    linear_combination (1 - η) ^ 3 * hdd' + (-(1 - η) * c * d' + (2 - η)) * hηη)
  refine ⟨k₃ * k₂ * k₁, mul_mem (mul_mem hk₃ hk₂) hk₁, ?_⟩
  simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
  rw [e₃, e₂, e₁]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-η * x i - z i + (η + 1) * x' i) * hηη
end GlobalTheory.EvenLatIwasawa
