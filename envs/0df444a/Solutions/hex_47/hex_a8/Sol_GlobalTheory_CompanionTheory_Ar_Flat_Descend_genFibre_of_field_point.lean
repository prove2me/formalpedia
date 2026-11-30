-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Descend.genFibre_of_field_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:50:37.662254+00:00
-- url     : https://prove2.me/submissions/6c83293b-a1c1-46db-be50-96cf22a0db71

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
import Theorems.hex_5e.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_genMap_germ
import Theorems.hex_4d.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_val_algX
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
namespace GlobalTheory.CompanionTheory.Ar.Flat.Descend
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (O : Type) [CommRing O] [IsDomain O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O))
    (h1 : ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)))
    (X' : Scheme.{0}) (C : Type) [Field C] [Algebra O C] (s' : X' ⟶ Spec (CommRingCat.of C)) (f : X' ⟶ X)
    (hC : Function.Injective (algebraMap O C))
    (hw : f ≫ s = s' ≫ Spec.map (CommRingCat.ofHom (algebraMap O C)))
    (q' : X') (h : genPt ξ ⤳ f q') : (⟨f q', h⟩ : Cpt ξ) ∈ genFibre O ξ := by
  intro o ho
  let p : Cpt ξ := ⟨f q', h⟩
  let r : Γ(Spec (CommRingCat.of O), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom o
  let g : Γ(X, s ⁻¹ᵁ ⊤) := (s.app ⊤).hom r
  have hgX : g = algX s (s ⁻¹ᵁ ⊤) o := by
    simp only [g, r, algX, RingHom.comp_apply, Scheme.Hom.app_eq_appLE]
  have hpt : (s (f q')) ∈ (Spec (CommRingCat.of O)).basicOpen r := by
    have e1 : s (f q') = Spec.map (CommRingCat.ofHom (algebraMap O C)) (s' q') := by
      have := congrArg (fun m : X' ⟶ Spec (CommRingCat.of O) => m q') hw
      simpa using this
    rw [e1]
    have e2 : (Spec (CommRingCat.of O)).basicOpen r = PrimeSpectrum.basicOpen (R := O) o :=
      basicOpen_eq_of_affine (R := CommRingCat.of O) o
    rw [e2]
    show o ∉ (PrimeSpectrum.comap (algebraMap O C) (s' q')).asIdeal
    intro hm
    have hm' : algebraMap O C o ∈ (show PrimeSpectrum C from s' q').asIdeal := hm
    rw [Ideal.eq_bot_of_prime (show PrimeSpectrum C from s' q').asIdeal] at hm'
    exact ho (hC (by simpa using hm'))
  have hpb : f q' ∈ X.basicOpen g := by
    have := Scheme.preimage_basicOpen s r
    rw [← this]
    exact hpt
  have hmem : f q' ∈ s ⁻¹ᵁ ⊤ := trivial
  have hu : IsUnit (X.presheaf.germ (s ⁻¹ᵁ ⊤) (f q') hmem g) := (X.mem_basicOpen g (f q') hmem).1 hpb
  have hv : genMap ξ p (X.presheaf.germ (s ⁻¹ᵁ ⊤) (f q') hmem g) = algebraMap O Ω o :=
    (genMap_germ ξ _ p hmem g).trans (by rw [hgX, val_algX h1])
  obtain ⟨w, hw'⟩ := hu.exists_right_inv
  have h0 : algebraMap O Ω o ≠ 0 := by
    rw [← hv]
    exact (hu.map (genMap ξ p)).ne_zero
  refine ⟨h0, ⟨_, hv⟩, ⟨w, ?_⟩⟩
  have := congrArg (genMap ξ p) hw'
  rw [map_mul, map_one, hv] at this
  exact eq_inv_of_mul_eq_one_right this
end GlobalTheory.CompanionTheory.Ar.Flat.Descend
