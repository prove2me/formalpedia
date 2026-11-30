-- Prove2me | solution 1 for GlobalTheory.ArtinTransport.chi_artin_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T18:24:48.337899+00:00
-- url     : https://prove2.me/submissions/0b95db74-92a9-426e-a8c9-1851fb5c9ba7

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRestrictScalarsPowModInertia
import Definitions.hex_a5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinTransportAlgClosureEquiv
import Theorems.hex_30.hex_48.Thm_GlobalTheory_ArtinTransport_isFrob_comap
import Theorems.hex_6d.hex_d6.Thm_GlobalTheory_ArtinTransport_mem_Ine_comap
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_ArtinTransport_exists_conj
import Theorems.hex_64.hex_b2.Thm_GlobalTheory_ArtinTransport_isPlaceOver_comap
import Theorems.hex_f3.hex_ab.Thm_GlobalTheory_ArtinTransport_normV_eq_pow
import Theorems.hex_48.hex_b9.Thm_GlobalTheory_FrobRestrict_isFrob_pow
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_01.hex_d3.Thm_ReciprocityTheory_Gal_inv_mul_mem_Ine_of_isFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.ArtinTransport
namespace GlobalTheory.ArtinTransport
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (E' Ω' : Type) [Field E'] [NumberField E'] [Field Ω'] [Algebra E' Ω'] [IsAlgClosure E' Ω'] [Algebra E E'] (φ : Ω ≃+* Ω'), (∀ x, φ (algebraMap E Ω x) = algebraMap E' Ω' (algebraMap E E' x)) → ∀ (art : Neutral.B1.Ideles E →* GlobalTheory.HeckeGal.Gab E Ω) (art' : Neutral.B1.Ideles E' →* GlobalTheory.HeckeGal.Gab E' Ω'), GlobalTheory.HeckeGal.IsGlobalArtin art → GlobalTheory.HeckeGal.IsGlobalArtin art' → ∀ (ρ : GlobalTheory.HeckeGal.Gab E' Ω' →* GlobalTheory.HeckeGal.Gab E Ω), (∀ (τ : Formalism.ConjugateSelfDual.G E' Ω') (σ : Formalism.ConjugateSelfDual.G E Ω), (∀ z, φ (σ z) = τ (φ z)) → ρ (GlobalTheory.HeckeGal.toAb E' Ω' τ) = GlobalTheory.HeckeGal.toAb E Ω σ) → ∀ (B : Type) [CommGroup B] (χ : GlobalTheory.HeckeGal.Gab E Ω →* B) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E')), w.asIdeal.comap (algebraMap (NumberField.RingOfIntegers E) (NumberField.RingOfIntegers E')) = v.asIdeal → (∀ x, Formalism.L2.Host.IsUnitAt v x → χ (art (Neutral.B1.localIdele E v x)) = 1) → (∀ x, Formalism.L2.Host.IsUnitAt w x → χ (ρ (art' (Neutral.B1.localIdele E' w x))) = 1) ∧ ∀ x ϖ, Formalism.L2.Host.IsUnifAt w x → Formalism.L2.Host.IsUnifAt v ϖ → χ (ρ (art' (Neutral.B1.localIdele E' w x))) = χ (art (Neutral.B1.localIdele E v ϖ)) ^ w.asIdeal.inertiaDeg (NumberField.RingOfIntegers E) := by
  intro E Ω _ _ _ _ _ E' Ω' _ _ _ _ _ _ φ hφ art art' ha ha' ρ hρ B _ χ v w hwv hχ
  obtain ⟨A', hA'⟩ := exists_isPlaceOver (F := E') Ω' w
  have hA : IsPlaceOver (A'.comap φ.toRingHom) v := isPlaceOver_comap φ hφ hwv hA'

  have hI : ∀ ι ∈ Ine (F := E) (A'.comap φ.toRingHom), χ (toAb E Ω ι) = 1 := by
    intro ι hι
    obtain ⟨u, hu, e⟩ := (ha.ine v _ hA (toAb E Ω ι)).mpr ⟨ι, hι, rfl⟩
    rw [← e]
    exact hχ u hu
  refine ⟨fun x hx => ?_, fun x ϖ hx hϖ => ?_⟩
  · obtain ⟨τ, hτ, e⟩ := (ha'.ine w A' hA' _).mp ⟨x, hx, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_conj φ hφ τ
    rw [← e, hρ τ σ hσ]
    exact hI σ (mem_Ine_comap A' φ hσ hτ)
  · obtain ⟨τ, hτ, e⟩ := (ha'.frob w A' hA' _).mp ⟨x, hx, rfl⟩
    obtain ⟨σ₀, hσ₀, e₀⟩ := (ha.frob v _ hA _).mp ⟨ϖ, hϖ, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_conj φ hφ τ
    have hσi : ∀ z, φ (σ⁻¹ z) = τ⁻¹ (φ z) := by
      intro z
      have h1 : τ (τ⁻¹ (φ z)) = τ (φ (σ⁻¹ z)) := by
        rw [mul_inv_apply, ← hσ, mul_inv_apply]
      exact (τ.injective h1).symm
    set f := w.asIdeal.inertiaDeg (𝓞 E)
    have hF : IsFrob (F := E) (A'.comap φ.toRingHom) (normV v ^ f) σ := by
      rw [← normV_eq_pow hwv]
      exact isFrob_comap A' φ hσ hτ
    have hm := hI _ (inv_mul_mem_Ine_of_isFrob (GlobalTheory.FrobRestrict.isFrob_pow hσ₀ f) hF)
    rw [← e, hρ _ _ hσi, ← e₀, map_inv, map_inv, map_inv, map_inv, inv_pow, inv_inj]
    rw [map_mul, map_mul, map_inv, map_inv, map_pow, map_pow] at hm
    exact (inv_mul_eq_one.mp hm).symm
end GlobalTheory.ArtinTransport
