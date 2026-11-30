-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig.exists_integral_leftInverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:56.800381+00:00
-- url     : https://prove2.me/submissions/c4badb10-ed22-4e75-bc36-a6351924fcb5

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_d0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FractionFieldEigenBasisDescends
import Theorems.hex_20.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_FlatEig_exists_retraction
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
theorem _root_.solution {V K : Type} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] {g n : ℕ}
    (W : Submodule K (Fin g → K)) (b : Fin n → Fin g → K) (hb : LinearIndependent K b)
    (hsp : Submodule.span V (Set.range b) = stdLat V K g ⊓ W.restrictScalars V) :
    ∃ m : Fin n → Fin g → V, ∀ i i', ∑ k, algebraMap V K (m i k) * b i' k =
      if i = i' then 1 else 0 := by
  let φ : (Fin g → V) →ₗ[V] (Fin g → K) :=
    LinearMap.pi fun k => (Algebra.linearMap V K).comp (LinearMap.proj k)
  let N : Submodule V (Fin g → V) := (W.restrictScalars V).comap φ
  have hNsat : ∀ (c : V) (x : Fin g → V), c ≠ 0 → c • x ∈ N → x ∈ N := by
    intro c x hc hx
    have hc' : algebraMap V K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective V K)).2 hc
    have h1 : φ (c • x) ∈ W := hx
    rw [map_smul, ← algebraMap_smul K c (φ x)] at h1
    have h2 := W.smul_mem (algebraMap V K c)⁻¹ h1
    rw [smul_smul, inv_mul_cancel₀ hc', one_smul] at h2
    exact h2
  obtain ⟨r, hr⟩ := exists_retraction N hNsat
  have hbmem : ∀ i', b i' ∈ stdLat V K g ⊓ W.restrictScalars V := by
    intro i'
    rw [← hsp]
    exact Submodule.subset_span ⟨i', rfl⟩
  have hβ : ∀ i' k, ∃ v : V, algebraMap V K v = b i' k := by
    intro i' k
    have h : ∀ k, b i' k ∈ (algebraMap V K).range := (Submodule.mem_inf.1 (hbmem i')).1
    exact RingHom.mem_range.1 (h k)
  choose β hβ using hβ
  have hφβ : ∀ i', φ (β i') = b i' := fun i' => funext fun k => hβ i' k
  have hβN : ∀ i', β i' ∈ N := by
    intro i'
    show φ (β i') ∈ W
    rw [hφβ]
    exact (Submodule.mem_inf.1 (hbmem i')).2
  have hinj : Function.Injective fun r : V => r • (1 : K) := by
    intro x y hxy
    exact IsFractionRing.injective V K (by simpa [Algebra.smul_def] using hxy)
  have hbV : LinearIndependent V b := hb.restrict_scalars hinj
  have hψ : ∀ y : N, (φ ∘ₗ N.subtype) y ∈ Submodule.span V (Set.range b) := by
    intro y
    rw [hsp]
    refine Submodule.mem_inf.2 ⟨?_, y.2⟩
    show ∀ k, φ y k ∈ (algebraMap V K).range
    intro k
    exact RingHom.mem_range.2 ⟨(y : Fin g → V) k, rfl⟩
  let ψ : N →ₗ[V] Submodule.span V (Set.range b) :=
    LinearMap.codRestrict _ (φ ∘ₗ N.subtype) hψ
  let F : Fin n → (Fin g → V) →ₗ[V] V := fun i =>
    Finsupp.lapply i ∘ₗ hbV.repr ∘ₗ ψ ∘ₗ r
  refine ⟨fun i k => F i (fun j => if k = j then 1 else 0), fun i i' => ?_⟩
  have hF : F i (β i') = if i = i' then 1 else 0 := by
    have hr' : r (β i') = ⟨β i', hβN i'⟩ := LinearMap.congr_fun hr ⟨β i', hβN i'⟩
    have hrep : hbV.repr (ψ ⟨β i', hβN i'⟩) = Finsupp.single i' 1 :=
      hbV.repr_eq_single i' _ (hφβ i')
    change hbV.repr (ψ (r (β i'))) i = _
    rw [hr', hrep, Finsupp.single_apply]
    by_cases h : i = i'
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  have hsum : F i (β i') = ∑ k, β i' k * F i (fun j => if k = j then 1 else 0) := by
    rw [LinearMap.pi_apply_eq_sum_univ (F i) (β i')]
    simp only [smul_eq_mul]
  calc ∑ k, algebraMap V K (F i (fun j => if k = j then 1 else 0)) * b i' k
      = algebraMap V K (∑ k, β i' k * F i (fun j => if k = j then 1 else 0)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, hβ, mul_comm]
    _ = if i = i' then 1 else 0 := by
        rw [← hsum, hF]
        split_ifs <;> simp
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
