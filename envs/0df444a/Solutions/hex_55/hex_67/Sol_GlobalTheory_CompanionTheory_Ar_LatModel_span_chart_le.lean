-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.span_chart_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:17:36.631195+00:00
-- url     : https://prove2.me/submissions/2dcd454e-0eb3-48f7-b44b-8223a73f608b

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_ratio_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {K : Type} [Fintype K] {ι : K → Type}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c c' : (k : K) → ι k} {p : Cpt ξ} (h : InChart ξ (seg y) c p)
    (h' : InChart ξ (seg y) c' p) (a : K → ℤ) (e₀ : E) :
    Submodule.span (regAt ξ p) {(∏ k, y ⟨k, c' k⟩ ^ a k) • e₀} ≤
      Submodule.span (regAt ξ p) {(∏ k, y ⟨k, c k⟩ ^ a k) • e₀} := by
  rw [Submodule.span_le, Set.singleton_subset_iff]
  have hm : (∏ k, (y ⟨k, c' k⟩ / y ⟨k, c k⟩) ^ a k) ∈ regAt ξ p := by
    refine prod_mem fun k _ => ?_
    rcases Int.eq_nat_or_neg (a k) with ⟨n, hn | hn⟩
    · rw [hn, zpow_natCast]; exact pow_mem (ratio_mem h k _).2 _
    · rw [hn, zpow_neg, zpow_natCast, ← inv_pow, inv_div]; exact pow_mem (ratio_mem h' k _).2 _
  have e : (∏ k, y ⟨k, c' k⟩ ^ a k) • e₀ =
      (⟨_, hm⟩ : regAt ξ p) • ((∏ k, y ⟨k, c k⟩ ^ a k) • e₀) := by
    show _ = (∏ k, (y ⟨k, c' k⟩ / y ⟨k, c k⟩) ^ a k) • ((∏ k, y ⟨k, c k⟩ ^ a k) • e₀)
    rw [smul_smul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [div_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ (ratio_mem h k (c k)).1)]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
end GlobalTheory.CompanionTheory.Ar.LatModel
