-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.symm_last_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:00:23.068651+00:00
-- url     : https://prove2.me/submissions/4bc7ef43-234f-406e-a868-4cd9ec847542

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_08.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_isProjVarF_of_ratDiv
import Theorems.hex_3b.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_swap4
import Theorems.hex_d2.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cycEval_congr
import Theorems.hex_54.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_exists_form_avoid
import Theorems.hex_75.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isProjVarF_of_mem_divSupp
import Theorems.hex_6c.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isRatSection_sec
import Theorems.hex_dc.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_mem_of_ratDiv_ne_zero
import Theorems.hex_de.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_not_mem_of_mem_divSupp_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {I : IFamily F ι} (hI : IsFieldIntersection I) {V : Ideal (MRingOver F ι)}
    {n : ℕ} (hV : IsProjVarF V (n + 2)) (L : Fin n → K → ℤ) (a b : K → ℤ) :
    I V (n + 2) (Fin.snoc (α := fun _ => K → ℤ) (Fin.snoc (α := fun _ => K → ℤ) L a) b) =
      I V (n + 2) (Fin.snoc (α := fun _ => K → ℤ) (Fin.snoc (α := fun _ => K → ℤ) L b) a) := by
  classical
  set J : Ideal (MRingOver F ι) → ℤ := fun W => I W n L with hJ
  have hs := isRatSection_sec (F := F) (ι := ι) hV.1 b
  set s₁ := secNum F ι V b with hs₁
  set s₂ := secDen F ι V b with hs₂
  obtain ⟨α, β, hα, hβ, hs₁V, hs₂V, hαβ⟩ := id hs
  set S : Set (Ideal (MRingOver F ι)) := divSupp V s₁ ∪ divSupp V s₂ ∪ {V} with hSdef
  have hSf : S.Finite :=
    ((divSupp_finite V s₁).union (divSupp_finite V s₂)).union (Set.finite_singleton V)
  have hS : ∀ W ∈ S, IsMultiProjPrime W := by
    rintro W ((hW | hW) | hW)
    · exact (isProjVarF_of_mem_divSupp hV hα hs₁V hW).1
    · exact (isProjVarF_of_mem_divSupp hV hβ hs₂V hW).1
    · rw [Set.mem_singleton_iff.mp hW]
      exact hV.1
  obtain ⟨d₀, hd₀⟩ := exists_form_avoid S hSf hS
  obtain ⟨t₁, ht₁, ht₁S⟩ := hd₀ (d₀ + fun k => (a k).toNat) (fun k => by simp)
  obtain ⟨t₂, ht₂, ht₂S⟩ := hd₀ (d₀ + fun k => (-a k).toNat) (fun k => by simp)
  have hVS : V ∈ S := Or.inr rfl
  have ht₁V := ht₁S V hVS
  have ht₂V := ht₂S V hVS
  have hsecW : ∀ W ∈ S, IsRatSection W a t₁ t₂ := fun W hW =>
    ⟨_, _, ht₁, ht₂, ht₁S W hW, ht₂S W hW, fun k => by
      have := Int.toNat_sub_toNat_neg (a k)
      simp only [Pi.add_apply, Nat.cast_add]
      omega⟩
  have hs₁t₁ : ∀ W ∈ divSupp V s₁, t₁ ∉ W := fun W hW => ht₁S W (Or.inl (Or.inl hW))
  have hs₁t₂ : ∀ W ∈ divSupp V s₁, t₂ ∉ W := fun W hW => ht₂S W (Or.inl (Or.inl hW))
  have hs₂t₁ : ∀ W ∈ divSupp V s₂, t₁ ∉ W := fun W hW => ht₁S W (Or.inl (Or.inr hW))
  have hs₂t₂ : ∀ W ∈ divSupp V s₂, t₂ ∉ W := fun W hW => ht₂S W (Or.inl (Or.inr hW))
  have h1 : I V (n + 2) (Fin.snoc (α := fun _ => K → ℤ) (Fin.snoc (α := fun _ => K → ℤ) L a) b) =
      cycEval (fun W => I W (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L a)) (ratDiv V s₁ s₂) :=
    hI.2 V (n + 1) _ b _ _ hV hs
  have h2 : I V (n + 2) (Fin.snoc (α := fun _ => K → ℤ) (Fin.snoc (α := fun _ => K → ℤ) L b) a) =
      cycEval (fun W => I W (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L b)) (ratDiv V t₁ t₂) :=
    hI.2 V (n + 1) _ a _ _ hV (hsecW V hVS)
  have h3 : cycEval (fun W => I W (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L a)) (ratDiv V s₁ s₂) =
      cycEval (fun W => cycEval J (ratDiv W t₁ t₂)) (ratDiv V s₁ s₂) := by
    apply cycEval_congr
    intro W hW
    have hWS : W ∈ S := by
      rcases mem_of_ratDiv_ne_zero hW with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    exact hI.2 W n L a t₁ t₂ (multi_isProjVarF_of_ratDiv hV hs hW) (hsecW W hWS)
  have h4 : cycEval (fun W => I W (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L b)) (ratDiv V t₁ t₂) =
      cycEval (fun W => cycEval J (ratDiv W s₁ s₂)) (ratDiv V t₁ t₂) := by
    apply cycEval_congr
    intro W hW
    have hWv := multi_isProjVarF_of_ratDiv hV (hsecW V hVS) hW
    have hsW : IsRatSection W b s₁ s₂ := by
      refine ⟨α, β, hα, hβ, ?_, ?_, hαβ⟩
      · rcases mem_of_ratDiv_ne_zero hW with h | h
        · exact not_mem_of_mem_divSupp_swap (n := n + 1) hV hα ht₁ hs₁V ht₁V hs₁t₁ h
        · exact not_mem_of_mem_divSupp_swap (n := n + 1) hV hα ht₂ hs₁V ht₂V hs₁t₂ h
      · rcases mem_of_ratDiv_ne_zero hW with h | h
        · exact not_mem_of_mem_divSupp_swap (n := n + 1) hV hβ ht₁ hs₂V ht₁V hs₂t₁ h
        · exact not_mem_of_mem_divSupp_swap (n := n + 1) hV hβ ht₂ hs₂V ht₂V hs₂t₂ h
    exact hI.2 W n L b s₁ s₂ hWv hsW
  rw [h1, h2, h3, h4]
  exact multi_swap4 hV J hα hβ ht₁ ht₂ hs₁V hs₂V ht₁V ht₂V hs₁t₁ hs₁t₂ hs₂t₁ hs₂t₂
end ReciprocityTheory.ChartRestriction.G.AI.I1
