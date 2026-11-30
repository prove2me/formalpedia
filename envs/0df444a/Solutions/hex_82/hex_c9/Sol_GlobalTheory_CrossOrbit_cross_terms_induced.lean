-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.cross_terms_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:45:45.88793+00:00
-- url     : https://prove2.me/submissions/c4b46ee8-fa54-4f5c-9f65-ab1de4f9fda1

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
import Theorems.hex_e8.hex_29.Thm_GlobalTheory_CrossOrbit_crossTerm_shift
import Theorems.hex_7f.hex_1f.Thm_GlobalTheory_CrossOrbit_prod_add_eq_sum
import Theorems.hex_04.hex_e6.Thm_GlobalTheory_CrossOrbit_crossTerm_univ
import Theorems.hex_24.hex_62.Thm_GlobalTheory_CrossOrbit_crossTerm_empty
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_CrossOrbit_sum_orbits
import Theorems.hex_66.hex_31.Thm_GlobalTheory_CrossOrbit_ind_off
import Theorems.hex_88.hex_ea.Thm_GlobalTheory_CrossOrbit_ind_inl
import Theorems.hex_7e.hex_a5.Thm_GlobalTheory_CrossOrbit_virt_crossTerm
import Theorems.hex_08.hex_60.Thm_GlobalTheory_BI_virt_mul_comap_conj_ind_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
namespace GlobalTheory.CrossOrbit
theorem _root_.solution : ∀ (G Γ : Type) [Group G] [Finite G] [Group Γ] [Fintype Γ] (φ : Γ →* MulAut G) (s : Γ), (Nat.card Γ).Prime → s ≠ 1 → ∀ a b : G → ℂ, a ∈ Virt ℂ ℂ G → b ∈ Virt ℂ ℂ G → ∃ Z ∈ Virt ℂ ℂ (G ⋊[φ] Γ), (∀ g, Z (inl g) = ∏ t : Γ, (a (φ t g) + b (φ t g)) - ∏ t : Γ, a (φ t g) - ∏ t : Γ, b (φ t g)) ∧ ∀ δ, Z (inl δ * inr s) = 0 := by
  intro G Γ _ _ _ _ φ s hp hs a b ha hb
  letI : Fintype G := Fintype.ofFinite G
  haveI : Finite (G ⋊[φ] Γ) := Finite.of_equiv _ (sdEquiv φ).symm
  have hVG := virt_mul_comap_conj_ind_linear G
  have hVS := virt_mul_comap_conj_ind_linear (G ⋊[φ] Γ)
  refine ⟨∑ q : MulAction.orbitRel.Quotient Γ (Finset Γ),
    if q.out ≠ ∅ ∧ q.out ≠ Finset.univ then
      ind (inl : G →* G ⋊[φ] Γ).range (fun n => crossTerm φ a b q.out ((inlEquiv φ).symm n)) else 0,
    ?_, ?_, ?_⟩
  · refine AddSubgroup.sum_mem _ fun q _ => ?_
    split_ifs
    · exact hVS.2.2.2.1 _ _ (hVG.2.1 _ (virt_crossTerm φ ha hb _) _ (inlEquiv φ).symm.toMonoidHom)
    · exact zero_mem _
  · intro g
    rw [Finset.sum_apply]
    have hq : ∀ q : MulAction.orbitRel.Quotient Γ (Finset Γ),
        (if q.out ≠ ∅ ∧ q.out ≠ Finset.univ then
          ind (inl : G →* G ⋊[φ] Γ).range (fun n => crossTerm φ a b q.out ((inlEquiv φ).symm n)) else 0) (inl g) =
        if q.out ≠ ∅ ∧ q.out ≠ Finset.univ then ∑ u : Γ, crossTerm φ a b (u • q.out) g else 0 := by
      intro q
      split_ifs
      · rw [ind_inl φ _ (hVG.2.2.1 _ (virt_crossTerm φ ha hb _))]
        exact Finset.sum_congr rfl fun u _ => crossTerm_shift φ a b _ u g
      · rfl
    simp only [hq]
    rw [← sum_orbits hp (fun S => crossTerm φ a b S g), prod_add_eq_sum, ← crossTerm_univ φ a b g,
      ← crossTerm_empty φ a b g, eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    have hne : (∅ : Finset Γ) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
    have hsplit : ∀ S : Finset Γ, crossTerm φ a b S g =
        (if S ≠ ∅ ∧ S ≠ Finset.univ then crossTerm φ a b S g else 0) +
          (if S = ∅ then crossTerm φ a b S g else 0) + (if S = Finset.univ then crossTerm φ a b S g else 0) := by
      intro S
      by_cases h1 : S = ∅
      · subst h1; simp [hne]
      · by_cases h2 : S = Finset.univ
        · subst h2; simp [hne.symm]
        · simp [h1, h2]
    conv_rhs => rw [Finset.sum_congr rfl fun S _ => hsplit S]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  · intro δ
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs
    · exact ind_off φ _ δ hs
    · rfl
end GlobalTheory.CrossOrbit
