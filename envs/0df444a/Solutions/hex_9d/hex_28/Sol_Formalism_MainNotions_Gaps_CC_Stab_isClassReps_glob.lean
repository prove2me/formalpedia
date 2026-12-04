-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Stab.isClassReps_glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:04.992222+00:00
-- url     : https://prove2.me/submissions/cdfe7f98-f9d9-41ed-aa5a-46ff03b62ae6

import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_8a.hex_46.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab
import Theorems.hex_b0.hex_b0.Thm_Formalism_MainNotions_Gaps_CC_Stab_mk_eq_of_isom
import Theorems.hex_f9.hex_cd.Thm_Formalism_MainNotions_Gaps_CC_Stab_isom_of_mk_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Stab
open Formalism.UG Formalism.UG.CS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable [StarRing E] (σ : E →ₐ[F] E) (hσ : ∀ e, σ e = star e)
  (h : (n → E) →ₗ⋆[E] (n → E) →ₗ[E] E)
variable (hsymm : h.IsSymm) (hpos : ∀ x : n → E, x ≠ 0 → 0 < Algebra.trace ℚ E (h x x))
  (Λ : Submodule (𝓞 E) (n → E)) (hΛ : Submodule.IsLattice E Λ)
  (hIn : ∀ g ∈ UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F), globLat g Λ ∈ Formalism.HermitianLatticesTheory.genus h Λ)
  (hSurj : ∀ M ∈ Formalism.HermitianLatticesTheory.genus h Λ, ∃ g ∈ UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F), globLat g Λ = M)
include hσ hΛ hIn hSurj
namespace Formalism.MainNotions.Gaps.CC.Stab
theorem _root_.solution [Fintype (ClassSet (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ))]
    [DecidableEq (Submodule (𝓞 E) (n → E))]
    (s : ClassSet (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) → UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F))
    (hs : ∀ c, DoubleCoset.mk (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) (s c) = c) :
    Formalism.ThetaLiftIndependence.IsClassReps h Λ (Finset.univ.image (fun c =>
      globLat ((s c : UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F)) :
        GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ)) := by
  constructor
  · intro M hM
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hM
    exact hIn _ (s c).2
  · intro M hM
    obtain ⟨g, hg, rfl⟩ := hSurj M hM
    set c := DoubleCoset.mk (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) ⟨g, hg⟩ with hc
    obtain ⟨u, hu, huM⟩ := isom_of_mk_eq σ hσ h Λ (s c) ⟨g, hg⟩ (hs c)
    refine ⟨_, ⟨Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩, u, hu, huM⟩, ?_⟩
    rintro N ⟨hN, u', hu', hu'M⟩
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hN
    have : c = c' := by
      rw [hc, ← hs c']
      exact mk_eq_of_isom σ hσ h Λ hΛ ⟨g, hg⟩ (s c') u' hu' hu'M
    rw [this]
end Formalism.MainNotions.Gaps.CC.Stab
