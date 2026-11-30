-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep.exists_of_mem_idealV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:32:16.121828+00:00
-- url     : https://prove2.me/submissions/3ec92dcb-e7ae-4a2a-9f8f-736a157d3074

import Mathlib
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_f6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStep
import Theorems.hex_a5.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_apply_mem_idealV
import Theorems.hex_83.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_idealV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K A V k : Type} [Field K] [CommRing A] [AddCommGroup V] [Module K V] [Field k]
  [Algebra k K] [Algebra k A]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
theorem _root_.solution (τ : A →+* Module.End K V) {J₁ J : Ideal A} {t : A}
    (hc : ∀ (c : k) (y : V), τ (algebraMap k A c) y = algebraMap k K c • y)
    (hJt : ∀ a ∈ J, ∃ c : k, a - algebraMap k A c * t ∈ J₁) {y : V} (hy : y ∈ idealV τ J) :
    ∃ z, y - τ t z ∈ idealV τ J₁ := by
  have h : idealV τ J ≤ LinearMap.range (τ t) ⊔ idealV τ J₁ := idealV_le τ fun a ha v => by
    obtain ⟨c, hc'⟩ := hJt a ha
    have e : τ a v = τ t (algebraMap k K c • v) + τ (a - algebraMap k A c * t) v := by
      rw [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, hc, map_smul]
      abel
    rw [e]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (apply_mem_idealV τ hc' v)
  obtain ⟨p, ⟨z, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 (h hy)
  refine ⟨z, ?_⟩
  rw [← e, add_sub_cancel_left]
  exact hw
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
