-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedTensor.nonempty_equiv_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:51.270814+00:00
-- url     : https://prove2.me/submissions/9717bd82-c6b1-401d-a2d7-fb3cd174b2d8

import Mathlib
import Definitions.hex_23.hex_a4.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Places
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Theorems.hex_c0.hex_25.Thm_GroundTheory_Automorphic_RestrictedTensor_evalForm_tprod
import Theorems.hex_2d.hex_b3.Thm_GroundTheory_Automorphic_RestrictedTensor_isIrreducible_restrictedTensorRep
import Theorems.hex_6a.hex_71.Thm_GroundTheory_Automorphic_RestrictedTensor_isRestricted_self
import Theorems.hex_06.hex_d4.Thm_GroundTheory_Automorphic_RestrictedTensor_nonempty_equiv_of_matrixCoeff_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open Filter Function Module Set PiTensorProduct
open scoped TensorProduct RestrictedProduct
variable {ι : Type*} {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, TotallyDisconnectedSpace (G v)]
  {K : ∀ v, Subgroup (G v)} [hKo : Fact (∀ v, IsOpen (K v : Set (G v)))]
  [hKc : ∀ v, CompactSpace (K v)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Πʳ v, [G v, K v]) V}
  {W : ι → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
  {π : ∀ v, Representation ℂ (G v) (W v)} {ξ : ∀ v, W v}
namespace GroundTheory.Automorphic.RestrictedTensor
theorem _root_.solution (hρirr : ρ.IsIrreducible) (hπ : ∀ v, IsAdmissible (π v))
    (hirr : ∀ v, (π v).IsIrreducible) (hξ : ∀ᶠ v in cofinite, ξ v ∈ fixedVectors (π v) (K v))
    (hξ0 : ∀ᶠ v in cofinite, ξ v ≠ 0)
    (hgel : ∀ᶠ v in cofinite, ∀ u ∈ fixedVectors (π v) (K v), ∃ c : ℂ, u = c • ξ v)
    (x : V) (Λ : Dual ℂ V) (l : ∀ v, Dual ℂ (W v)) (hl : ∀ᶠ v in cofinite, l v (ξ v) = 1)
    (hcoef : ∀ g : Πʳ v, [G v, K v], Λ (ρ g x) = ∏ᶠ v, l v (π v (g v) (ξ v)))
    (hne : Λ x ≠ 0) :
    Nonempty (ρ.Equiv (restrictedTensorRep π ξ hξ)) := by
  haveI := hρirr
  haveI := isIrreducible_restrictedTensorRep hπ hirr hξ hξ0 hgel
  refine nonempty_equiv_of_matrixCoeff_eq (v := x) (l := Λ)
    (w := ⟨tprod ℂ ξ, tprod_mem_restrictedTensor (isRestricted_self ξ)⟩)
    (m := evalForm ξ l hl ∘ₗ (restrictedTensor ξ).subtype) (fun g => ?_) ⟨1, by rwa [map_one]⟩
  rw [hcoef g]
  have hr : IsRestricted ξ fun v => π v (g v) (ξ v) := by
    filter_upwards [g.2, hξ] with v h1 h2
    exact h2 _ h1
  show _ = evalForm ξ l hl (tensorRep K π g (tprod ℂ ξ))
  rw [tensorRep_tprod, evalForm_tprod hr]
end GroundTheory.Automorphic.RestrictedTensor
