-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:04:32.970437+00:00
-- url     : https://prove2.me/submissions/65218899-22f9-4626-8089-e4049e8fca86

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_4b.hex_89.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleSum_eq
import Theorems.hex_fd.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_psi_split
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_86.hex_00.Thm_Formalism_L2_Th1_H_Tri_tripleSum_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution (hT : TripleData H α Λ₁ Λ₂ Λ₃) (p : V →+ V) (hporth : ∀ x y, H (p x) (y - p y) = 0)
    (hp1 : ∀ x ∈ Λ₁, p x ∈ Λ₁) {A₂ A₃ B₂ B₃ : Finset V} (hA₂ : ∀ x ∈ A₂, x ∈ partP p Λ₂)
    (hA₃ : ∀ x ∈ A₃, x ∈ partP p Λ₃) (hB₂ : ∀ x ∈ B₂, x ∈ partQ p Λ₂) (hB₃ : ∀ x ∈ B₃, x ∈ partQ p Λ₃) :
    tripleSum H α Λ₁ ((A₂ ×ˢ B₂).image fun w => w.1 + w.2) ((A₃ ×ˢ B₃).image fun w => w.1 + w.2)
      = tripleSum H α Λ₁ A₂ A₃ * tripleSum H α Λ₁ B₂ B₃ := by
  have hinj : ∀ {A B : Finset V}, (∀ x ∈ A, p x = x) → (∀ x ∈ B, p x = 0) →
      Set.InjOn (fun w : V × V => w.1 + w.2) ↑(A ×ˢ B) := by
    intro A B hA hB w hw w' hw' h
    rw [Finset.coe_product, Set.mem_prod] at hw hw'
    have h' := congrArg p h
    simp only [map_add, hA _ hw.1, hB _ hw.2, hA _ hw'.1, hB _ hw'.2, add_zero] at h'
    have h2 : w.2 = w'.2 := by simp only at h; rw [h'] at h; exact add_left_cancel h
    exact Prod.ext h' h2
  have hS2 : ∀ g : V → ℂ, ∑ y ∈ (A₂ ×ˢ B₂).image (fun w => w.1 + w.2), g y = ∑ w ∈ A₂ ×ˢ B₂, g (w.1 + w.2) :=
    fun g => Finset.sum_image (hinj (fun x hx => (hA₂ x hx).2) (fun x hx => (hB₂ x hx).2))
  have hS3 : ∀ g : V → ℂ, ∑ y ∈ (A₃ ×ˢ B₃).image (fun w => w.1 + w.2), g y = ∑ w ∈ A₃ ×ˢ B₃, g (w.1 + w.2) :=
    fun g => Finset.sum_image (hinj (fun x hx => (hA₃ x hx).2) (fun x hx => (hB₃ x hx).2))
  have hpt : ∀ a₃ ∈ A₃, ∀ b₃ ∈ B₃, ∀ a₂ ∈ A₂, ∀ b₂ ∈ B₂,
      tf H α Λ₁ (a₃ + b₃) (a₂ + b₂) = tf H α Λ₁ a₃ a₂ * tf H α Λ₁ b₃ b₂ := by
    intro a₃ ha₃ b₃ hb₃ a₂ ha₂ b₂ hb₂
    unfold tf
    have ex : a₃ + b₃ + (a₂ + b₂) = (a₃ + a₂) + (b₃ + b₂) := by abel
    by_cases c1 : a₃ + a₂ ∈ Λ₁
    · by_cases c2 : b₃ + b₂ ∈ Λ₁
      · rw [if_pos (by rw [ex]; exact Λ₁.add_mem c1 c2), if_pos c1, if_pos c2]
        exact psi_split hT p hporth (hA₂ _ ha₂) (hA₃ _ ha₃) (hB₂ _ hb₂) (hB₃ _ hb₃) c1 c2
      · rw [if_neg c2, mul_zero, if_neg]
        intro h; apply c2
        rw [ex] at h
        have := Λ₁.sub_mem h c1
        rwa [show a₃ + a₂ + (b₃ + b₂) - (a₃ + a₂) = b₃ + b₂ by abel] at this
    · rw [if_neg c1, zero_mul, if_neg]
      intro h; apply c1
      have := hp1 _ h
      simp only [map_add, (hA₃ _ ha₃).2, (hB₃ _ hb₃).2, (hA₂ _ ha₂).2, (hB₂ _ hb₂).2, add_zero] at this
      exact this
  rw [tripleSum_eq, tripleSum_eq, tripleSum_eq]
  simp only [hS2, hS3]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₃ ha₃ => ?_
  refine Finset.sum_congr rfl fun b₃ hb₃ => ?_
  rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
  exact Finset.sum_congr rfl fun b₂ hb₂ => hpt a₃ ha₃ b₃ hb₃ a₂ ha₂ b₂ hb₂
end Formalism.L2.PairingIndexBounds.Eq.Mu
