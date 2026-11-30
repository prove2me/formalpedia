-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.exists_baseChange_secEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:37:18.003465+00:00
-- url     : https://prove2.me/submissions/7938175c-656a-4bf2-970c-75521cae288b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_ad.hex_bc.Thm_GlobalTheory_GeomPointSections_exists_secEquiv
import Theorems.hex_09.hex_18.Thm_GlobalTheory_GeomPointSections_exists_theta_up
import Theorems.hex_ea.hex_7d.Thm_GlobalTheory_GeomPointSections_exists_totalIso
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
namespace GlobalTheory.GeomPointSections
theorem _root_.solution (hBC : PolBaseChangeSt) {S S' : Scheme.{0}} (P : PolAV S) (f : S' ⟶ S) :
    ∃ P' : PolAV S', P'.g = P.g ∧ ∀ n : ℤ,
      ∃ (E : SecM P'.A P'.L n (baseOver S') ≃+ SecM P.A P.L n (Over.mk f))
        (σ : Γ((baseOver S').left, ⊤) → Γ((Over.mk f).left, ⊤)), Function.Bijective σ ∧
        (∀ c x, E (c • x) = σ c • E x) ∧
        ∀ θ' : ThetaGrp P'.A P'.L n (baseOver S'), ∃ θ : ThetaGrp P.A P.L n (Over.mk f),
          ∀ s₁' s₂' : LB.Sec (LPow P'.A P'.L n (baseOver S')), IsActOf P'.A P'.L n θ' s₁' s₂' →
            IsActOf P.A P.L n θ (SecM.toSec P.A (E (SecM.ofSec P'.A s₁'))) (SecM.toSec P.A (E (SecM.ofSec P'.A s₂'))) := by
  obtain ⟨P', g, hg, hdim, hmul, hiso⟩ := hBC S S' f P
  obtain ⟨w, hw⟩ := LBIso.symm hiso
  have hw' := (isGen_iff w).1 hw
  obtain ⟨h, k, hk, hk', hs, hf, hx⟩ := exists_totalIso hg hmul
  refine ⟨P', hdim, fun n => ?_⟩
  obtain ⟨E, hE, hR⟩ := exists_secEquiv hw' P.isLB P'.isLB hk hk' hs (fun c => c)
    (fun c => congrArg (fun q => q.appTop.hom c) hf) n
  refine ⟨E, fun c => c, Function.bijective_id, hE, fun θ' => ?_⟩
  obtain ⟨x, e₁, e₂⟩ := hx θ'.pt
  obtain ⟨θ, hθ⟩ := exists_theta_up hw' P.isLB P'.isLB hk hs θ' x e₁ e₂
  exact ⟨θ, fun s₁' s₂' => hθ _ _ s₁' s₂' (hR (SecM.ofSec P'.A s₁')) (hR (SecM.ofSec P'.A s₂'))⟩
end GlobalTheory.GeomPointSections
