-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Spread.exists_away_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:54:03.662375+00:00
-- url     : https://prove2.me/submissions/b5798d3c-ac80-44b3-a6b8-bcc8f8ebe527

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChange
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_dd.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompat
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5f.hex_fa.Thm_GlobalTheory_Frames_ChgBC_spMap_comp_ring
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Spread
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Spread
theorem _root_.solution {X : Scheme.{0}} {S R : Type} [CommRing S] [CommRing R] (x : Sp R ⟶ X) [IsOpenImmersion x]
    (w : Sp S ⟶ X) (q : Ideal S) [q.IsPrime] (θ : R →+* Localization.AtPrime q)
    (h : spMap θ ≫ x = spMap (algebraMap S (Localization.AtPrime q)) ≫ w) :
    ∃ (g₀ : S) (θ₀ : R →+* Localization.Away g₀), g₀ ∉ q ∧
      spMap θ₀ ≫ x = spMap (algebraMap S (Localization.Away g₀)) ≫ w ∧
      ∀ ι : Localization.Away g₀ →+* Localization.AtPrime q,
        ι.comp (algebraMap S _) = algebraMap S _ → ι.comp θ₀ = θ := by
  let p : PrimeSpectrum S := ⟨q, inferInstance⟩
  let t : Sp (Localization.AtPrime q) := (IsLocalRing.closedPoint (Localization.AtPrime q) : PrimeSpectrum _)
  have hcl : (spMap (algebraMap S (Localization.AtPrime q))) t = (p : Sp S) :=
    PrimeSpectrum.ext (Localization.AtPrime.comap_maximalIdeal)
  have hmem : w (p : Sp S) ∈ Set.range x := by
    refine ⟨(spMap θ) t, ?_⟩
    have := congrArg (fun f : Sp (Localization.AtPrime q) ⟶ X => f t) h
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, hcl]
  have hopen : IsOpen (w ⁻¹' Set.range x : Set (PrimeSpectrum S)) :=
    x.opensRange.isOpen.preimage w.continuous
  obtain ⟨_, ⟨g₀, rfl⟩, hg, hle⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show p ∈ (w ⁻¹' Set.range x : Set (PrimeSpectrum S)) from hmem) hopen
  have hrange : Set.range (spMap (algebraMap S (Localization.Away g₀)) ≫ w) ⊆ Set.range x := by
    rintro _ ⟨y, rfl⟩
    have hy : (spMap (algebraMap S (Localization.Away g₀))) y ∈
        ((PrimeSpectrum.basicOpen g₀ : TopologicalSpace.Opens (PrimeSpectrum S)) : Set (PrimeSpectrum S)) := by
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away g₀) g₀]
      exact ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hle hy
  let ℓ := IsOpenImmersion.lift x _ hrange
  have hℓ : ℓ ≫ x = _ := IsOpenImmersion.lift_fac x _ hrange
  let θ₀ : R →+* Localization.Away g₀ := (Spec.preimage ℓ).hom
  have hθ₀ : spMap θ₀ = ℓ := by
    simp only [spMap, θ₀, CommRingCat.ofHom_hom, Spec.map_preimage]
  refine ⟨g₀, θ₀, hg, by rw [hθ₀, hℓ], fun ι hι => ?_⟩
  have e : spMap (ι.comp θ₀) ≫ x = spMap θ ≫ x := by
    rw [← GlobalTheory.Frames.ChgBC.spMap_comp_ring, Category.assoc, hθ₀, hℓ, ← Category.assoc,
      GlobalTheory.Frames.ChgBC.spMap_comp_ring, hι, h]
  have e' := (cancel_mono x).1 e
  have e'' := Spec.map_injective e'
  exact congrArg CommRingCat.Hom.hom e''
end GlobalTheory.CompanionTheory.Ar.LocFn.Spread
