-- Prove2me | solution 1 for GlobalTheory.FinTF.sum_cosetSet_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:19:29.50409+00:00
-- url     : https://prove2.me/submissions/978c115f-c5eb-4b63-bb47-fa1ce5202e55

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
import Theorems.hex_58.hex_a4.Thm_GlobalTheory_FinTF_cosetSet_finite
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.FinTF
theorem _root_.solution {Γ K : Subgroup G} (ξ : Representation ℂ Γ W)
    (hloc : ∀ x : G, Finite (GlobalTheory.LKLoc.locPart Γ K x)) (φ : G → W)
    (h1 : ∀ γ : Γ, ∀ g, φ ((γ : G) * g) = ξ γ (φ g)) (h2 : ∀ k ∈ K, ∀ g, φ (g * k) = φ g) (x g : G) :
    ∑ᶠ γ ∈ cosetSet Γ K x g, ξ γ (φ x) = (Nat.card (cosetSet Γ K x g) : ℂ) • φ g := by
  have hfin := cosetSet_finite hloc x g
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_congr rfl (g := fun _ => φ g)]
  · rw [Finset.sum_const, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin, Nat.cast_smul_eq_nsmul]
  · intro γ hγ
    rw [Set.Finite.mem_toFinset] at hγ
    have hk : x⁻¹ * ((γ : G)⁻¹ * g) ∈ K := hγ
    have := h1 γ (x * (x⁻¹ * ((γ : G)⁻¹ * g)))
    rw [h2 _ hk] at this
    rw [← this]
    congr 1
    group
end GlobalTheory.FinTF
