-- Prove2me | solution 1 for GlobalTheory.ProperFinite.nonempty_coh_pushforward_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:01:18.268484+00:00
-- url     : https://prove2.me/submissions/90ae542e-c40b-4a68-bbdf-888874283719

import Mathlib
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Theorems.hex_e3.hex_2f.Thm_GlobalTheory_cechAcyclicMod_iff_of_le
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
theorem _root_.solution (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)] [Algebra R Γ(X', ⊤)]
    (π : X' ⟶ X) (hπ : ∀ r, π.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(X', ⊤) r)
    (E : X'.Modules) [((Scheme.Modules.pushforward π).obj E).IsQuasicoherent] {m : ℕ} {U : Fin m → X.Opens}
    (hc : ⨆ i, U i = ⊤) (hU : ∀ s : Finset (Fin m), s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i))
    (hE : ∀ s : Finset (Fin m), s.Nonempty → ∀ q, 0 < q → Subsingleton (cohOn E (π ⁻¹ᵁ (⨅ i ∈ s, U i)) q))
    (p : ℕ) : Nonempty (coh ((Scheme.Modules.pushforward π).obj E) p ≃ₗ[R] coh E p) := by
  have hc' : π ⁻¹ᵁ ⊤ ≤ ⨆ i, π ⁻¹ᵁ U i := by rw [← Scheme.Hom.preimage_iSup, hc]
  have ha : CechAcyclicMod (π ⁻¹ᵁ ⊤) (fun i => π ⁻¹ᵁ U i) E :=
    (cechAcyclicMod_iff_of_le fun _ => le_top).2 fun s hs q hq => by
      have := hE s hs q hq
      have e : π ⁻¹ᵁ (⊤ ⊓ ⨅ i ∈ s, U i) = ⊤ ⊓ ⨅ i ∈ s, π ⁻¹ᵁ U i := preimage_cechOpen π ⊤ U s
      rwa [← top_inf_eq (⨅ i ∈ s, U i), e, top_inf_eq] at this
  exact ⟨(cechHEquivCoh R hc hU _ p).symm ≪≫ₗ
    ((HomologicalComplex.homologyFunctor _ _ p).mapIso (cechPushforwardIso ⊤ U E hπ)).toLinearEquiv ≪≫ₗ
    cechHEquivCohOn R hc' ha p⟩
end GlobalTheory.ProperFinite
