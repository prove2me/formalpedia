-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_coord_eq_sum_coeff_not_mem_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:20:37.166741+00:00
-- url     : https://prove2.me/submissions/fa776664-fdd3-42d7-bad8-4c1097f78359

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AdaptedParameters
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_47.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_FormallyEtaleCoordinates
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_88.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtGenericPoint
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_7f.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeMorphismProperties
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_37.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsAddHypersurface
import Theorems.hex_01.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_mem_support_of_ideal_le_primeIdealOf
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_25.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_algebra_formallyEtale
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_ba.hex_47.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_etaleCoordinates_coord
import Theorems.hex_7d.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ideal_eq_span_coord
import Theorems.hex_c4.hex_55.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_isScalarTower
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_e3.hex_a9.Thm_FunctorialResolution_EmbeddedResolution_ideal_le_primeIdealOf
import Theorems.hex_fd.hex_de.Thm_FunctorialResolution_EmbeddedResolution_notMem_support_of_mem_opens_of_restrictIdeal_eq_top
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem exists_coeffs_of_mem_span_image {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] (y : ι → R) (S : Finset ι) (z : R)
    (hz : z ∈ Ideal.span (y '' (S : Set ι))) :
    ∃ a : ι → R, z = ∑ j ∈ S, a j * y j := by
  classical
  have hle : Ideal.span (y '' (S : Set ι)) ≤
      ({ carrier := {w : R | ∃ a : ι → R, w = ∑ j ∈ S, a j * y j}
         add_mem' := by
           rintro u v ⟨au, rfl⟩ ⟨av, rfl⟩
           refine ⟨fun i => au i + av i, ?_⟩
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun i _ => by ring
         zero_mem' := ⟨0, by simp⟩
         smul_mem' := by
           rintro r u ⟨au, rfl⟩
           refine ⟨fun i => r * au i, ?_⟩
           rw [smul_eq_mul, Finset.mul_sum]
           exact Finset.sum_congr rfl fun i _ => by ring } : Ideal R) := by
    rw [Ideal.span_le]
    rintro w ⟨j, hj, rfl⟩
    have hjS : j ∈ S := Finset.mem_coe.mp hj
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem j hjS]
    · simp
    · intro i _ hij
      simp [hij]
  exact hle hz
private theorem ideal_eq_span_coord_of_restrictIdeal_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : EtaleChart p U m) (I : X.IdealSheafData) (j : Fin m)
    (h : restrictIdeal I U = c.coordIdeal {j}) :
    I.ideal ⟨U, hU⟩ = Ideal.span ({c.coord j} : Set Γ(X, U)) := by
  rw [c.ideal_eq_span_coord hU I {j} h, Finset.coe_singleton, Set.image_singleton]
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) {m : ℕ} (c : EtaleChart p U m)
    (lab : ℕ → Option (Fin m)) (S : Finset (Fin m)) {m' : ℕ} (c' : EtaleChart p U m')
    (j0 : Fin m') (lab' : ℕ → Option (Fin m')) (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData)
    (hxZ : x ∈ Z.support)
    (hlab : IsCoordLabeling c lab N)
    (hZU : restrictIdeal Z U = c.coordIdeal S)
    (hHU : restrictIdeal H U = c'.coordIdeal {j0})
    (hlab' : IsCoordLabeling c' (fun i => lab' (i + 1)) N)
    (hj0 : ∀ i : ℕ, i < N.length → lab' (i + 1) ≠ some j0)
    (hHZ : H ≤ Z) :
    ∃ a : Fin m → Γ(X, U),
      c'.coord j0 = ∑ j ∈ S, a j * c.coord j ∧
      ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        ∀ i : ℕ, i < N.length → lab i ≠ some j := by
  classical
  let instAlgBase : Algebra k Γ(X, U) := sectionsAlgebra k p U
  let instAlgPoly : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have instTower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.isScalarTower
  have instFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.algebra_formallyEtale hU
  obtain ⟨D, hD1, hD0⟩ : ∃ D : Derivation k Γ(X, U) Γ(X, U),
      D (c'.coord j0) = 1 ∧ ∀ t : Fin m', t ≠ j0 → D (c'.coord t) = 0 := by
    refine ⟨EtaleCoordinates.partialDeriv k (ULift.{u} (Fin m')) Γ(X, U) (ULift.up j0), ?_, ?_⟩
    · rw [← c'.etaleCoordinates_coord j0]
      exact EtaleCoordinates.partialDeriv_coord_self k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up j0)
    · intro t ht
      rw [← c'.etaleCoordinates_coord t]
      exact EtaleCoordinates.partialDeriv_coord_of_ne k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up j0) (ULift.up t) (fun hcon => ht (congrArg ULift.down hcon).symm)
  have hZideal : Z.ideal ⟨U, hU⟩ = Ideal.span (c.coord '' (S : Set (Fin m))) :=
    c.ideal_eq_span_coord hU Z S hZU
  have hZP : Z.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_le_primeIdealOf Z hU hx hxZ
  have hcP : ∀ j ∈ S, c.coord j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    refine hZP ?_
    rw [hZideal]
    exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
  have hHideal : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.coord j0} : Set Γ(X, U)) :=
    ideal_eq_span_coord_of_restrictIdeal_eq hU c' H j0 hHU
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Γ(X, U), c'.coord j0 = ∑ j ∈ S, a j * c.coord j := by
    refine exists_coeffs_of_mem_span_image c.coord S (c'.coord j0) ?_
    rw [← hZideal]
    refine hHZ ⟨U, hU⟩ ?_
    rw [hHideal]
    exact Ideal.subset_span rfl
  refine ⟨a, ha, ?_⟩
  by_cases hex : ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
      ∀ i : ℕ, i < N.length → lab i ≠ some j
  · exact hex
  · exfalso
    have hlabelMem : ∀ j ∈ S, ∀ i : ℕ, i < N.length → lab i = some j →
        D (c.coord j) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      intro j hjS i hi hli
      obtain ⟨-, hsome⟩ := hlab i hi
      have hNideal : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.coord j} : Set Γ(X, U)) :=
        ideal_eq_span_coord_of_restrictIdeal_eq hU c (N[i]'hi) j (hsome j hli)
      have hNle : (N[i]'hi).ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
        rw [hNideal, Ideal.span_le, Set.singleton_subset_iff]
        exact hcP j hjS
      obtain ⟨hnone', hsome'⟩ := hlab' i hi
      cases hlv : lab' (i + 1) with
      | none =>
          exact absurd (mem_support_of_ideal_le_primeIdealOf (N[i]'hi) hU hx hNle)
            (notMem_support_of_mem_opens_of_restrictIdeal_eq_top (N[i]'hi) U (hnone' hlv) x hx)
      | some t =>
          have htj0 : t ≠ j0 := fun hcon =>
            hj0 i hi (hlv.trans (congrArg Option.some hcon))
          have hNideal' : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c'.coord t} : Set Γ(X, U)) :=
            ideal_eq_span_coord_of_restrictIdeal_eq hU c' (N[i]'hi) t (hsome' t hlv)
          have hct : c'.coord t ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            refine hNle ?_
            rw [hNideal']
            exact Ideal.subset_span rfl
          have hmem : c.coord j ∈ Ideal.span ({c'.coord t} : Set Γ(X, U)) := by
            rw [← hNideal', hNideal]
            exact Ideal.subset_span rfl
          obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hmem
          have hDv : D (c.coord j) = c'.coord t * D v := by
            rw [← hv, Derivation.leibniz, hD0 t htj0, smul_zero, zero_add, smul_eq_mul]
          rw [hDv]
          exact Ideal.mul_mem_right _ _ hct
    have hone : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      have hsum : (1 : Γ(X, U)) = ∑ j ∈ S, (a j * D (c.coord j) + c.coord j * D (a j)) := by
        calc (1 : Γ(X, U)) = D (c'.coord j0) := hD1.symm
          _ = D (∑ j ∈ S, a j * c.coord j) := by rw [ha]
          _ = ∑ j ∈ S, D (a j * c.coord j) := map_sum D (fun j => a j * c.coord j) S
          _ = ∑ j ∈ S, (a j * D (c.coord j) + c.coord j * D (a j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Derivation.leibniz, smul_eq_mul]
      rw [hsum]
      refine Ideal.sum_mem _ fun j hj => add_mem ?_ ?_
      · by_cases hlj : ∃ i : ℕ, i < N.length ∧ lab i = some j
        · obtain ⟨i, hi, hli⟩ := hlj
          exact Ideal.mul_mem_left _ _ (hlabelMem j hj i hi hli)
        · have haj : a j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            by_contra hajP
            exact hex ⟨j, hj, hajP, fun i hi hli => hlj ⟨i, hi, hli⟩⟩
          exact Ideal.mul_mem_right _ _ haj
      · exact Ideal.mul_mem_right _ _ (hcP j hj)
    exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone)
end FunctorialResolution.EmbeddedResolution
