-- Prove2me | solution 1 for GlobalTheory.ProperFinite.finite_coh_of_forall_modification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:21:34.561175+00:00
-- url     : https://prove2.me/submissions/2b282dba-95c4-44bc-bd77-7c1291fdefb7

import Mathlib
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Theorems.hex_80.hex_d4.Thm_GlobalTheory_ProperFinite_finite_coh_of_modification
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_ProperFinite_support_pushforward_ssubset
import Theorems.hex_34.hex_2f.Thm_GlobalTheory_QCoh_devissage
import Theorems.hex_51.hex_6d.Thm_GlobalTheory_QCoh_finite_sections_pushforward
import Theorems.hex_bb.hex_25.Thm_P2M_GlobalTheory_cohOn_forall_finite__9ed7f3adb97b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory GlobalTheory.ProperFinite
variable {X X' : Scheme.{0}}
namespace GlobalTheory.ProperFinite
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Sp R) [IsProper f]
    (h : ∀ (Z : Scheme.{0}) [IsIntegral Z] (ι : Z ⟶ X) [IsClosedImmersion ι], ∃ (Z' : Scheme.{0}) (π : Z' ⟶ Z)
      (U : Z.Opens), IsProjOver (π ≫ ι ≫ f) ∧ (U : Set Z).Nonempty ∧ IsIso (π ∣_ U))
    (F : X.Modules) [IsFiniteQC F] : letI := algebraΓOfHom f; ∀ p, Module.Finite R (coh F p) := by
  letI := algebraΓOfHom f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := {}
  refine devissage X (fun F => ∀ p, Module.Finite R (coh F p)) (fun F hF p => ?_)
    (fun S hS _ _ h₁ h₃ => cohOn.forall_finite₂ R hS ⊤ h₁ h₃) (fun Z hZ ih G hG p => ?_) F inferInstance
  · have := cohOn.subsingleton_of_isZero hF ⊤ p
    infer_instance
  · have := isIntegral_red hZ
    letI := algebraΓOfHom (redι Z ≫ f)
    obtain ⟨Z', π, U, hP, hU, _⟩ := h _ (redι Z)
    have := finite_coh_of_modification (redι Z ≫ f) π hP hU (fun E hE hv q => by
      have := ih ((Scheme.Modules.pushforward (redι Z)).obj E)
        ⟨inferInstance, fun V hV => finite_sections_pushforward _ _ hV (hF := finite_sections E (hV.preimage _))⟩
        (range_redι Z ▸ support_pushforward_ssubset (redι Z) E hv) q
      exact Module.Finite.equiv (coh.pushforwardEquiv R (g := redι Z) (fun _ => rfl) E q)) G p
    exact Module.Finite.equiv (coh.pushforwardEquiv R (g := redι Z) (fun _ => rfl) G p).symm
end GlobalTheory.ProperFinite
