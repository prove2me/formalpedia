-- Prove2me | solution 1 for GlobalTheory.VBExt.bijective_add_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:58:28.825275+00:00
-- url     : https://prove2.me/submissions/b38c9585-a41c-4e8f-9931-52e3eab60146

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory.Twist (resM resM_resM app_resM)
open GlobalTheory.QCoh (appLinear appLinear_apply)
open GlobalTheory GlobalTheory.VBExt
namespace GlobalTheory.VBExt
theorem _root_.solution {X : Scheme.{0}} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (V : X.Opens) (σ : Γ(S.X₃, V) →ₗ[Γ(X, V)] Γ(S.X₂, V)) (hσ : ∀ t, S.g.app V (σ t) = t) :
    Function.Bijective ((appLinear S.f V).coprod σ) := by
  have := hS.mono_f
  have hex (t : Γ(S.X₂, V)) (ht : S.g.app V t = 0) : ∃ u, S.f.app V u = t :=
    (QCoh.exact_app_of_exact_of_mono hS.exact V t).1 ht
  have hz (u : Γ(S.X₁, V)) : S.g.app V (S.f.app V u) = 0 :=
    (QCoh.exact_app_of_exact_of_mono hS.exact V _).2 ⟨u, rfl⟩
  have hinj : Function.Injective (appLinear S.f V) := QCoh.injective_app_of_mono S.f V
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, t⟩ h
    rw [LinearMap.coprod_apply, appLinear_apply] at h
    have h3 : t = 0 := by
      have := congrArg (S.g.app V) h
      rwa [map_add, hz, hσ, zero_add, map_zero] at this
    subst h3
    rw [map_zero, add_zero] at h
    have hu : u = 0 := hinj (by rw [map_zero, appLinear_apply]; exact h)
    rw [hu]; rfl
  · intro t
    obtain ⟨u, hu⟩ := hex (t - σ (S.g.app V t)) (by rw [map_sub, hσ, sub_self])
    exact ⟨(u, S.g.app V t), by rw [LinearMap.coprod_apply, appLinear_apply, hu, sub_add_cancel]⟩
end GlobalTheory.VBExt
