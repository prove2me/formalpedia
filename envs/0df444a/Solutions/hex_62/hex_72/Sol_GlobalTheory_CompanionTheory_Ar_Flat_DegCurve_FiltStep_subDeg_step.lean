-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep.subDeg_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:24.098831+00:00
-- url     : https://prove2.me/submissions/13c1f008-3090-4644-bfb0-c720cdba5471

import Mathlib
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_f6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStep
import Theorems.hex_a5.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_apply_mem_idealV
import Theorems.hex_83.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_idealV_le
import Theorems.hex_0c.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_apply_mem_of_mul_mem
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_exists_local
import Theorems.hex_5a.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubQuot_isBun_sub_quot
import Theorems.hex_7d.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Crv_deg_shortExact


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
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (L : C.I → AddSubgroup V) (k A : Type) [Field k] [Algebra k K] [CommRing A] [Algebra k A] (τ : A →+* Module.End K V) (r : ℕ) (χ : A →ₐ[k] k) (J₁ J : Ideal A) (t : A) (l : A →ₗ[k] k), IsBun C L → (∀ a, IsHom C L L (τ a)) → (∀ (c : k) (x : V), τ (algebraMap k A c) x = algebraMap k K c • x) → (∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) → (∀ i, FreeAt C k τ L r i) → J₁ ≤ J → t ∈ J → (∀ a ∈ J, ∃ c : k, a - algebraMap k A c * t ∈ J₁) → (∀ a ∈ RingHom.ker χ, a * t ∈ J₁) → (∀ a ∈ J₁, l a = 0) → l t = 1 → subDeg C L (idealV τ J) = subDeg C L (idealV τ J₁) + deg C (quot C L (idealV τ (RingHom.ker χ))) := by
  intro K _ C V _ _ _ L k A _ _ _ _ τ r χ J₁ J t l hL hτ hc _ hF hJ ht hJt hmt hl hlt
  rcases isEmpty_or_nonempty C.I with hI | ⟨⟨i₀⟩⟩
  · simp [subDeg, deg, finsum_of_isEmpty]
  have hW : idealV τ J₁ ≤ idealV τ J :=
    idealV_le τ fun a ha v => apply_mem_idealV τ (hJ ha) v
  choose P hP1 hP2 hP3 hP4 using fun i =>
    exists_local C τ χ l hL hc (hF i) hJt hmt hl hlt
  let g : idealV τ J →ₗ[K] V ⧸ idealV τ (RingHom.ker χ) :=
    (idealV τ (RingHom.ker χ)).mkQ ∘ₗ P i₀ ∘ₗ (idealV τ J).subtype
  have hg : ∀ y : idealV τ J, g y = Submodule.Quotient.mk (P i₀ y) := fun y => rfl
  have hgT : ∀ z, g ⟨τ t z, apply_mem_idealV τ ht z⟩ = Submodule.Quotient.mk z := fun z => by
    rw [hg]
    exact (Submodule.Quotient.eq _).2 (hP3 i₀ z)
  have hS : ShortExact C (sub C L (idealV τ J₁)) (sub C L (idealV τ J))
      (quot C L (idealV τ (RingHom.ker χ))) (Submodule.inclusion hW) g := by
    refine ⟨Submodule.inclusion_injective hW, fun y => ⟨fun h => ?_, ?_⟩, fun z => ?_,
      fun i x => Iff.rfl, fun i z => ⟨?_, ?_⟩⟩
    · rw [hg, Submodule.Quotient.mk_eq_zero] at h
      have h2 := hP1 i₀ y y.2
      have h3 := apply_mem_of_mul_mem τ hmt h
      have h4 : (y : V) ∈ idealV τ J₁ := by simpa using add_mem h2 h3
      exact ⟨⟨y, h4⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      rw [hg]
      show Submodule.Quotient.mk (P i₀ (w : V)) = 0
      rw [hP2 i₀ w w.2]
      simp
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨_, hgT z⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨τ t z, apply_mem_idealV τ ht z⟩, hτ t i z hz, hgT z⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨P i y, hP4 i y hy, ?_⟩
      have h1 : P i₀ (y : V) = P i₀ (τ t (P i y)) := by
        have := hP2 i₀ _ (hP1 i y y.2)
        rwa [map_sub, sub_eq_zero] at this
      rw [hg, h1]
      exact ((Submodule.Quotient.eq _).2 (hP3 i₀ (P i y))).symm
  have hB := (SubQuot.isBun_sub_quot K C V L (idealV τ J) hL).1
  exact (deg_shortExact K C _ _ _ _ _ _ _ _ hB hS).2.2
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
