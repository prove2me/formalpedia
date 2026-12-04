-- Prove2me | solution 1 for GlobalTheory.TrivRep.exists_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:52:32.650134+00:00
-- url     : https://prove2.me/submissions/5a23a583-5cda-469e-a215-a7310af53bfb

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProjStatement
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_c0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TrivOnOfSubsingleton
import Theorems.hex_64.hex_af.Thm_GlobalTheory_TrivRep_eq_zero_of_away
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TrivRep
namespace GlobalTheory.TrivRep
theorem _root_.solution {R : Type} [CommRing R] (P : ∀ (S : Type) [CommRing S], (R →+* S) → Prop)
    (hP : ∀ (S : Type) [CommRing S] (g : R →+* S) (T : Type) [CommRing T] (h : S →+* T), P S g → P T (h.comp g))
    (H : ∀ p : PrimeSpectrum R, ∃ r ∉ p.asIdeal, ∃ I : Ideal R, ∀ (S : Type) [CommRing S] (g : R →+* S),
      IsUnit (g r) → (P S g ↔ I ≤ RingHom.ker g)) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] (g : R →+* S),
      (∀ q : PrimeSpectrum S, ∃ s ∉ q.asIdeal, P _ ((algebraMap S (Localization.Away s)).comp g)) ↔
        I ≤ RingHom.ker g := by
  classical
  choose r hr J hJ using H
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (PrimeSpectrum.basicOpen (r p) : Set (PrimeSpectrum R)))
    (fun p => (PrimeSpectrum.basicOpen (r p)).isOpen) (fun p _ => Set.mem_iUnion.2 ⟨p, hr p⟩)
  have ht' : ∀ (S : Type) [CommRing S] (g : R →+* S) (q : PrimeSpectrum S), ∃ i ∈ t, g (r i) ∉ q.asIdeal := by
    intro S _ g q
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (PrimeSpectrum.comap g q)))
    exact ⟨i, hi, h⟩
  let T := fun i => Localization.Away (r i) ⧸ (J i).map (algebraMap R (Localization.Away (r i)))
  let φ : ∀ i, R →+* T i := fun i => (Ideal.Quotient.mk _).comp (algebraMap R (Localization.Away (r i)))
  have hφ : ∀ i, P _ (φ i) := fun i =>
    (hJ i _ (φ i) ((IsLocalization.Away.algebraMap_isUnit (r i)).map (Ideal.Quotient.mk _))).2 fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
  have hk : ∀ i (S : Type) [CommRing S] (g : R →+* S), IsUnit (g (r i)) → P S g →
      RingHom.ker (φ i) ≤ RingHom.ker g := by
    intro i S _ g hu hg a ha
    have h₁ : (J i).map (algebraMap R (Localization.Away (r i))) ≤
        RingHom.ker (IsLocalization.Away.lift (S := Localization.Away (r i)) (r i) hu) := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.Away.lift_eq]
      exact (hJ i S g hu).1 hg hb
    have h₂ := h₁ (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    rwa [RingHom.mem_ker, IsLocalization.Away.lift_eq] at h₂
  refine ⟨⨅ i ∈ t, RingHom.ker (φ i), fun S _ g => ⟨fun h a ha => ?_, fun h q => ?_⟩⟩
  · refine eq_zero_of_away (g a) fun q => ?_
    obtain ⟨s, hs, hPs⟩ := h q
    obtain ⟨i, hi, hq⟩ := ht' S g q
    have hu : IsUnit (algebraMap S (Localization.Away (s * g (r i))) (s * g (r i))) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul, IsUnit.mul_iff] at hu
    have h₁ := hP _ _ _ (IsLocalization.Away.lift (S := Localization.Away s) s hu.1) hPs
    rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp] at h₁
    refine ⟨s * g (r i), fun hm => (q.isPrime.mem_or_mem hm).elim hs hq, ?_⟩
    exact hk i _ _ hu.2 h₁ ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ha i) hi)
  · obtain ⟨i, hi, hq⟩ := ht' S g q
    have hu : IsUnit (algebraMap S (Localization.Away (g (r i))) (g (r i))) :=
      IsLocalization.Away.algebraMap_isUnit _
    refine ⟨g (r i), hq, (hJ i _ _ hu).2 fun a ha => ?_⟩
    have h₁ : ∀ j, ∃ n : ℕ, φ j (r i ^ n * a) = 0 := fun j => by
      have h₂ := (hJ i _ _ (IsLocalization.Away.algebraMap_isUnit (φ j (r i)))).1
        (hP _ _ _ (algebraMap (T j) (Localization.Away (φ j (r i)))) (hφ j)) ha
      obtain ⟨⟨_, n, rfl⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (φ j (r i))) _ _).1 h₂
      exact ⟨n, by rw [map_mul, map_pow]; exact hc⟩
    choose n hn using h₁
    have h₃ : r i ^ (∑ j ∈ t, n j) * a ∈ ⨅ i ∈ t, RingHom.ker (φ i) := by
      refine (Submodule.mem_iInf _).2 fun j => (Submodule.mem_iInf _).2 fun hj => ?_
      rw [← Finset.add_sum_erase t n hj, add_comm, pow_add, _root_.mul_assoc]
      exact Ideal.mul_mem_left _ _ (hn j)
    have h₄ : g (r i ^ (∑ j ∈ t, n j) * a) = 0 := h h₃
    rw [RingHom.mem_ker, RingHom.comp_apply, ← (hu.pow (∑ j ∈ t, n j)).mul_right_eq_zero, ← map_pow,
      ← map_mul, ← map_pow, ← map_mul, h₄, map_zero]
end GlobalTheory.TrivRep
