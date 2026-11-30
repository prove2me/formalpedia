-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.Test.FF_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:44.210885+00:00
-- url     : https://prove2.me/submissions/1b5a5afb-76b5-46c8-b6be-be256b50b8db

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FFTTNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
namespace GlobalTheory.ZH
namespace ThetaSys.Test
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
    {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (τ : S.Test p y₀)
    (hs : ∀ c : S.perp τ.yy.ker →+ ZMod S.N,
      ∃ α : τ.X, (∀ v₀, τ.q α ≤ τ.q (α + S.N • v₀)) ∧ τ.wt α = c)
    (T : AddSubgroup S.Gam) (hT : T = S.perp τ.yy.ker) (c : T →+ ZMod S.N) : S.FF T c ≠ 0 := by
  subst hT
  obtain ⟨α, hα, rfl⟩ := hs c
  obtain ⟨k, hk, h⟩ := τ.eq α hα
  intro h0
  have h1 : (⟨S.FF _ (τ.wt α) k, hk⟩ : S.R) = 0 := Subtype.ext (congrFun h0 k)
  rw [h1, map_zero, norm_zero] at h
  exact (mul_pos τ.δ_pos (Real.exp_pos _)).ne h
end ThetaSys.Test
end GlobalTheory.ZH
