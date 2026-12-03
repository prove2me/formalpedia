-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedTensor.le_range_windowEmbed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:16.588552+00:00
-- url     : https://prove2.me/submissions/61ca2649-55e5-4456-b584-17eff8816f74

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_77.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Restricted
import Definitions.hex_29.hex_7d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TotallyDisconnectedSpaceRestrictedProduct
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Theorems.hex_ef.hex_9c.Thm_GroundTheory_Automorphic_RestrictedTensor_coe_fixedProj_tprod
import Theorems.hex_cd.hex_72.Thm_GroundTheory_Automorphic_RestrictedTensor_windowEmbed_tprod
import Theorems.hex_80.hex_17.Thm_GroundTheory_Automorphic_RestrictedTensor_isOpen_boxSubgroup
import Theorems.hex_e0.hex_22.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open PiTensorProduct Filter Function Module Set Topology
open scoped TensorProduct RestrictedProduct
variable {ι : Type*} {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, TotallyDisconnectedSpace (G v)]
  {K : ∀ v, Subgroup (G v)} [hKo : Fact (∀ v, IsOpen (K v : Set (G v)))]
  [hKc : ∀ v, CompactSpace (K v)]
  {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  {π : ∀ v, Representation ℂ (G v) (V v)} {ξ : ∀ v, V v}
variable (hπ : ∀ v, IsAdmissible (π v)) (hξ : ∀ᶠ v in cofinite, ξ v ∈ fixedVectors (π v) (K v))
  {K' : ∀ v, Subgroup (G v)} (hK'c : ∀ v, IsCompact (K' v : Set (G v)))
  (hK'o : ∀ v, IsOpen (K' v : Set (G v)))
include hπ hK'c hK'o
namespace GroundTheory.Automorphic.RestrictedTensor
theorem _root_.solution [DecidableEq ι] (hK'e : ∀ᶠ v in cofinite, K' v = K v)
    (S : Finset ι) (hSK : ∀ v ∉ S, K' v = K v)
    (hSgel : ∀ v ∉ S, ∀ u ∈ fixedVectors (π v) (K v), ∃ c : ℂ, u = c • ξ v)
    (hSξ : ∀ v ∉ S, ξ v ∈ fixedVectors (π v) (K v)) :
    (fixedVectors (restrictedTensorRep π ξ hξ) (boxSubgroup K K')).map
        (restrictedTensor ξ).subtype ≤
      LinearMap.range (windowEmbed (π := π) (K' := K') ξ S) := by
  have hπs : ∀ v, IsSmooth (π v) := fun v => (hπ v).1
  rintro _ ⟨t, ht, rfl⟩
  have hHc := isCompact_boxSubgroup_of_eq hK'c hK'e
  have hHo := isOpen_boxSubgroup hK'o hK'e
  have hts := isSmooth_restrictedTensorRep hπs hξ
  have h1 : t = (fixedProj _ hts hHc hHo t : restrictedTensor ξ) :=
    (fixedProj_apply_of_mem hts hHc hHo ht).symm
  rw [Submodule.subtype_apply, h1]
  obtain ⟨t₀, ht₀⟩ := t
  clear h1 ht
  induction ht₀ using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, rfl⟩ := ht
    rw [coe_fixedProj_tprod hπs hξ hK'c hK'o hK'e hx]
    set y : ∀ v, V v := fun v => (fixedProj (π v) (hπs v) (hK'c v) (hK'o v) (x v) : V v)
    have hyfix : ∀ v, y v ∈ fixedVectors (π v) (K' v) := fun v => Subtype.prop _
    have hy : IsRestricted ξ y := by
      filter_upwards [show ∀ᶠ v in cofinite, x v = ξ v from hx, hξ, hK'e] with v h1 h2 h3
      simp only [y, h1]
      exact fixedProj_apply_of_mem (hπs v) (hK'c v) (hK'o v) (by rw [h3]; exact h2)
    have hc : ∀ v, ∃ c : ℂ, v ∉ S → y v = c • ξ v := by
      intro v
      by_cases hv : v ∈ S
      · exact ⟨1, fun h => absurd hv h⟩
      · obtain ⟨c, hc⟩ := hSgel v hv (y v) (by rw [← hSK v hv]; exact hyfix v)
        exact ⟨c, fun _ => hc⟩
    choose c hc using hc
    set F : Finset ι := (isRestricted_iff_finite.1 hy).toFinset.filter (· ∉ S)
    set m : ∀ v, V v := extend ξ S fun v => y v
    have hym : F.piecewise (fun v => c v • m v) m = y := by
      funext v
      by_cases hvF : v ∈ F
      · rw [Finset.piecewise_eq_of_mem _ _ _ hvF]
        have hvS : v ∉ S := (Finset.mem_filter.1 hvF).2
        simp only [m, extend, hvS, dif_neg, not_false_eq_true]
        exact (hc v hvS).symm
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hvF]
        by_cases hvS : v ∈ S
        · simp [m, extend, hvS]
        · have : y v = ξ v := by
            by_contra hne
            exact hvF (Finset.mem_filter.2 ⟨by simpa using hne, hvS⟩)
          simp [m, extend, hvS, this]
    rw [← hym, MultilinearMap.map_piecewise_smul]
    refine Submodule.smul_mem _ _ ⟨tprod ℂ fun v => ⟨y v, hyfix v⟩, ?_⟩
    rw [windowEmbed_tprod]
  | zero =>
    exact (show ((fixedProj _ hts hHc hHo (0 : restrictedTensor ξ) : restrictedTensor ξ) :
      ⨂[ℂ] v, V v) ∈ _ by rw [map_zero]; exact Submodule.zero_mem _)
  | add a b ha' hb' ha hb =>
    have := map_add (fixedProj _ hts hHc hHo) ⟨a, ha'⟩ ⟨b, hb'⟩
    rw [show (⟨a + b, Submodule.add_mem _ ha' hb'⟩ : restrictedTensor ξ) = ⟨a, ha'⟩ + ⟨b, hb'⟩
      from rfl, this, Submodule.coe_add]
    exact Submodule.add_mem _ ha hb
  | smul r a ha' ha =>
    have := map_smul (fixedProj _ hts hHc hHo) r ⟨a, ha'⟩
    rw [show (⟨r • a, Submodule.smul_mem _ r ha'⟩ : restrictedTensor ξ) = r • ⟨a, ha'⟩
      from rfl, this, Submodule.coe_smul]
    exact Submodule.smul_mem _ _ ha
end GroundTheory.Automorphic.RestrictedTensor
