-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_sub_mem_isotypicKernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:20:09.816032+00:00
-- url     : https://prove2.me/submissions/4baa217a-bcf3-45b1-bb1d-c498e0c868e4

import Mathlib
import Definitions.hex_2c.hex_58.Def_GroundTheory_AutomorphicForms_CuspidalSplittingProjective
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Theorems.hex_4b.hex_eb.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_toRepresentation
import Theorems.hex_03.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_piRep
import Theorems.hex_91.hex_06.Thm_GroundTheory_Automorphic_Parabolic_exists_retraction
import Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_Parabolic_mem_isotypicKernel
import Theorems.hex_a9.hex_3f.Thm_GroundTheory_Automorphic_Parabolic_apply_mem_isotypicPart
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_47.hex_45.Thm_GroundTheory_Automorphic_Parabolic_exists_lift_of_isSupercuspidal
import Theorems.hex_16.hex_04.Thm_GroundTheory_Automorphic_Parabolic_isAdmissible_of_isIrreducible
import Theorems.hex_07.hex_0a.Thm_GroundTheory_Automorphic_algebraMap_intertwiningMap_bijective_of_isSmooth
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a6.hex_fc.Thm_GroundTheory_Automorphic_isSmooth_iff_forall_exists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ (GL (Fin n) F) V} {ρ : Representation ℂ (GL (Fin n) F) U}
  {ω : GL (Fin n) F → ℂ}
variable [π.IsIrreducible] (hπ : IsSmooth π) (hsc : IsSupercuspidal π)
  (hωπ : HasCentralChar π ω) (hρ : IsSmooth ρ) (hωρ : HasCentralChar ρ ω)
include hπ hsc hωπ hρ hωρ
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (u : U) :
    ∃ u' ∈ isotypicPart π ρ, u - u' ∈ isotypicKernel π ρ := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have hπa := isAdmissible_of_isIrreducible hπ
  obtain ⟨K, hKc, hKo, huK⟩ := (isSmooth_iff_forall_exists ρ).1 hρ u

  let ev : Representation.IntertwiningMap ρ π →ₗ[ℂ] V :=
    { toFun := fun Fm => Fm u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let E := LinearMap.range ev
  have hEK : E ≤ fixedVectors π K := by
    rintro _ ⟨Fm, rfl⟩
    exact map_mem_fixedVectors ρ Fm huK
  have : FiniteDimensional ℂ (fixedVectors π K) := hπa.2 K hKc hKo
  have : FiniteDimensional ℂ E := Submodule.finiteDimensional_of_le hEK
  let m := Module.finrank ℂ E
  let bE := Module.finBasis ℂ E
  have hb : ∀ i, ∃ Gi : Representation.IntertwiningMap ρ π, Gi u = (bE i : V) :=
    fun i => (bE i).2
  choose Gs hGs using hb

  let Γ : Representation.IntertwiningMap ρ (piRep π m) :=
    { toLinearMap := LinearMap.pi fun i => (Gs i).toLinearMap
      isIntertwining' := fun g => by
        ext x i
        simp [Representation.IntertwiningMap.isIntertwining] }
  have hΓ : ∀ x i, Γ x i = Gs i x := fun _ _ => rfl

  let W0 : Subrepresentation ρ :=
    ⟨Submodule.span ℂ (Set.range fun g => ρ g u), fun g x hx => by
      have hle : Submodule.span ℂ (Set.range fun h => ρ h u) ≤
          (Submodule.span ℂ (Set.range fun h => ρ h u)).comap (ρ g) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨h, rfl⟩
        exact Submodule.subset_span ⟨g * h, by simp [map_mul, Module.End.mul_apply]⟩
      exact hle hx⟩
  have huW0 : u ∈ W0.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
  have hvanish : ∀ H : Representation.IntertwiningMap ρ π, H u = 0 →
      ∀ x ∈ W0.toSubmodule, H x = 0 := by
    intro H hH x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      rw [Representation.IntertwiningMap.isIntertwining, hH, map_zero]
    | zero => exact map_zero H
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  let Γ0 := Γ.comp (subrepIncl W0)
  have hΓ0 : ∀ x i, Γ0 x i = Gs i (x : U) := fun _ _ => rfl
  have hρ0 := isSmooth_toRepresentation hρ W0
  have hωρ0 := hωρ.toRepresentation W0

  have hsurj : Surjective Γ0 := by
    by_contra hns
    let R : Subrepresentation (piRep π m) := Γ0.range
    have hRmem : ∀ y, y ∈ R.toSubmodule ↔ ∃ x, Γ0 x = y := fun y => Iff.rfl
    have hR : ∃ j, ∀ x, piIncl π m j x ∈ R.toSubmodule → x = 0 := by
      by_contra hall
      push Not at hall
      apply hns
      have hsub : ∀ j, ∀ x, piIncl π m j x ∈ R.toSubmodule := by
        intro j
        obtain ⟨x₀, hx₀R, hx₀⟩ := hall j
        let L : Subrepresentation π :=
          ⟨R.toSubmodule.comap (piIncl π m j).toLinearMap, fun g x hx => by
            rw [Submodule.mem_comap, Representation.IntertwiningMap.toLinearMap_apply,
              Representation.IntertwiningMap.isIntertwining]
            exact R.apply_mem_toSubmodule g hx⟩
        rcases eq_bot_or_eq_top L with h | h
        · exfalso
          have hx₀L : x₀ ∈ L.toSubmodule := hx₀R
          rw [h] at hx₀L
          exact hx₀ ((Submodule.mem_bot ℂ).1 hx₀L)
        · intro x
          have hxL : x ∈ L.toSubmodule := by rw [h]; exact Submodule.mem_top
          exact hxL
      intro y
      have hy : y ∈ R.toSubmodule := by
        rw [← Finset.univ_sum_single y]
        exact Submodule.sum_mem _ fun j _ => hsub j (y j)
      exact (hRmem y).1 hy
    obtain ⟨j, hj⟩ := hR
    obtain ⟨Φ, hΦj, hΦR⟩ := exists_retraction hπ hsc hωπ (isSmooth_piRep hπ m)
      (hωπ.piRep m) R (piIncl π m j) hj
    have hc : ∀ i, ∃ c : ℂ, ∀ x, Φ (piIncl π m i x) = c • x := fun i => by
      obtain ⟨c, hc⟩ := (algebraMap_intertwiningMap_bijective_of_isSmooth hπ).2
        (Φ.comp (piIncl π m i))
      exact ⟨c, fun x =>
        (congrArg (fun ψ : Representation.IntertwiningMap π π => ψ x) hc).symm⟩
    choose c hcx using hc
    have hΦ : ∀ y : Fin m → V, Φ y = ∑ i, c i • y i := fun y => by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hcx i (y i)
    have hzero : ∑ i, c i • bE i = 0 := by
      have h1 : Φ (Γ u) = 0 := hΦR _ ((hRmem _).2 ⟨⟨u, huW0⟩, rfl⟩)
      rw [hΦ] at h1
      apply Subtype.ext
      simpa [hΓ, hGs] using h1
    have hcj : c j = 0 := (Fintype.linearIndependent_iff.1 bE.linearIndependent) c hzero j
    have h1 : (1 : ℂ) • u₀ = c j • u₀ := by rw [one_smul, ← hcx j u₀, hΦj]
    rw [hcj, zero_smul, one_smul] at h1
    exact hu₀ h1

  have hlift : ∀ i, ∃ s : Representation.IntertwiningMap π W0.toRepresentation,
      Γ0.comp s = piIncl π m i := fun i =>
    exists_lift_of_isSupercuspidal hπ hsc hωπ hρ0 hωρ0 Γ0 hsurj (piIncl π m i)
  choose s hs using hlift
  let u' : U := ∑ i, (s i (Gs i u) : U)
  have hu'W0 : u' ∈ W0.toSubmodule := Submodule.sum_mem _ fun i _ => (s i (Gs i u)).2
  have hGu' : ∀ i, Gs i u' = Gs i u := by
    intro i
    have h2 : Γ0 (∑ k, s k (Gs k u)) = Γ u := by
      rw [map_sum]
      have h3 : ∀ k, Γ0 (s k (Gs k u)) = Pi.single k (Gs k u) := fun k => by
        rw [← Representation.IntertwiningMap.comp_apply, hs]
        rfl
      simp only [h3]
      exact Finset.univ_sum_single (Γ u)
    have h4 := congrFun h2 i
    rw [hΓ0, hΓ] at h4
    simpa [u'] using h4
  refine ⟨u', Submodule.sum_mem _ fun i _ => apply_mem_isotypicPart ((subrepIncl W0).comp (s i))
    (Gs i u), ?_⟩
  rw [mem_isotypicKernel]
  intro Fm
  have hFE : Fm u ∈ E := ⟨Fm, rfl⟩
  let a := bE.repr ⟨Fm u, hFE⟩
  have hFu : Fm u = ∑ i, a i • (bE i : V) := by
    have h5 := congrArg Subtype.val (bE.sum_repr ⟨Fm u, hFE⟩)
    rw [Submodule.coe_sum] at h5
    simp only [Submodule.coe_smul] at h5
    exact h5.symm
  let H : Representation.IntertwiningMap ρ π := Fm - ∑ i, a i • Gs i
  have hHx : ∀ x, H x = Fm x - ∑ i, a i • Gs i x := fun x => by
    simp [H, Representation.IntertwiningMap.sum_apply, Representation.IntertwiningMap.smul_apply]
  have hHu : H u = 0 := by
    rw [hHx, hFu]
    simp [hGs]
  have hHu' := hvanish H hHu u' hu'W0
  rw [hHx, sub_eq_zero] at hHu'
  rw [map_sub, hHu', hFu, sub_eq_zero]
  simp [hGu', hGs]
end GroundTheory.Automorphic.Parabolic
