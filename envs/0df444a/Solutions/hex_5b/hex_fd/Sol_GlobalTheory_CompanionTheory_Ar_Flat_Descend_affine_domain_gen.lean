-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Descend.affine_domain_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:38.460821+00:00
-- url     : https://prove2.me/submissions/a5d73ef4-70f4-442b-860d-fc5642e088d4

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
import Theorems.hex_73.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_germ_closedPoint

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
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Descend
theorem _root_.solution (ξ : Spec (CommRingCat.of Ω) ⟶ X) (hg : IsCptGen ξ) (W : X.Opens)
    (hW : IsAffineOpen W) (hne : genPt ξ ∈ W) [IsDomain Γ(X, W)] :
    (∀ q ∈ W, genPt ξ ⤳ q) ∧ Function.Injective (val ξ W hne) := by
  let x : W := ⟨genPt ξ, hne⟩
  letI := X.presheaf.algebra_section_stalk x
  haveI hloc := hW.isLocalization_stalk x
  have hinj : Function.Injective (algebraMap Γ(X, W) (X.presheaf.stalk x.1)) :=
    IsLocalization.injective _ (hW.primeIdealOf x).asIdeal.primeCompl_le_nonZeroDivisors
  have hfac : ∀ g, val ξ W hne g =
      (Scheme.stalkClosedPointTo ξ).hom (algebraMap Γ(X, W) (X.presheaf.stalk x.1) g) :=
    fun g => (germ_closedPoint ξ W hne g).symm
  have hP : (hW.primeIdealOf x).asIdeal = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    by_contra ha0
    have ha0' : a ≠ 0 := fun h => ha0 (by simp [h])
    have h1 : algebraMap Γ(X, W) (X.presheaf.stalk x.1) a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x.1) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (hW.primeIdealOf x).asIdeal a).2 ha
    have hz : algebraMap Γ(X, W) (X.presheaf.stalk x.1) a ≠ 0 := fun h =>
      ha0' (hinj (h.trans (map_zero _).symm))
    set z := algebraMap Γ(X, W) (X.presheaf.stalk x.1) a
    let φ : X.presheaf.stalk x.1 →+* Ω := (Scheme.stalkClosedPointTo ξ).hom
    have hφ : Function.Bijective φ := hg.bij
    have hy : φ z ≠ 0 := fun h => hz (hφ.1 (h.trans (map_zero _).symm))
    obtain ⟨w, hw⟩ := hφ.2 (φ z)⁻¹
    have hzw : z * w = 1 := hφ.1 (by rw [map_mul, map_one, hw, mul_inv_cancel₀ hy])
    exact h1 (IsUnit.of_mul_eq_one w hzw)
  refine ⟨fun q hq => ?_, fun a b hab => ?_⟩
  · let y : W := ⟨q, hq⟩
    have h1 : hW.primeIdealOf x ⤳ hW.primeIdealOf y :=
      (PrimeSpectrum.le_iff_specializes _ _).1 (by
        show (hW.primeIdealOf x).asIdeal ≤ (hW.primeIdealOf y).asIdeal
        rw [hP]
        exact bot_le)
    have h2 := h1.map hW.fromSpec.continuous
    rwa [IsAffineOpen.fromSpec_primeIdealOf, IsAffineOpen.fromSpec_primeIdealOf] at h2
  · rw [hfac, hfac] at hab
    exact hinj (hg.bij.1 hab)
end GlobalTheory.CompanionTheory.Ar.Flat.Descend
