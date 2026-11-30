-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LocModel.irreducible_intAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:33:36.276922+00:00
-- url     : https://prove2.me/submissions/a79fc114-b0d6-4c32-bd36-6faa7e513522

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocModel
variable {F' : Type} [Field F'] [NumberField F'] (v : HeightOneSpectrum (𝓞 F'))
namespace GlobalTheory.CompanionTheory.Ar.Flat.LocModel
theorem _root_.solution {π : intAt v} (hπ : v.valuation F' (π : F') = WithZero.exp (-1 : ℤ)) : Irreducible π := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : v.valuation F' ((u : intAt v) : F') * v.valuation F' (((u⁻¹ : (intAt v)ˣ) : intAt v) : F') = 1 := by
      rw [← map_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, map_one]
    rw [hπ] at h1
    have h2 : v.valuation F' (((u⁻¹ : (intAt v)ˣ) : intAt v) : F') ≤ 1 := (u⁻¹ : (intAt v)ˣ).1.2
    have h3 : WithZero.exp (-1 : ℤ) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    have h4 := mul_le_of_le_one_right' (a := WithZero.exp (-1 : ℤ)) h2
    rw [h1] at h4
    exact absurd h3 (not_lt.2 h4)
  · rintro a b rfl
    have h0 : ∀ c : intAt v, v.valuation F' (c : F') ≠ 0 → ∃ m : ℤ, m ≤ 0 ∧ v.valuation F' (c : F') = WithZero.exp m := by
      intro c hc
      refine ⟨WithZero.log _, ?_, (WithZero.exp_log hc).symm⟩
      have := c.2
      rw [← WithZero.exp_le_exp, WithZero.exp_log hc, WithZero.exp_zero]
      exact this
    have hab : v.valuation F' (a : F') * v.valuation F' (b : F') = WithZero.exp (-1 : ℤ) := by
      rw [← map_mul, ← Subring.coe_mul, hπ]
    have hne : WithZero.exp (-1 : ℤ) ≠ 0 := WithZero.exp_ne_zero
    obtain ⟨m, hm, ema⟩ := h0 a fun h => hne (by rw [← hab, h, zero_mul])
    obtain ⟨n, hn, emb⟩ := h0 b fun h => hne (by rw [← hab, h, mul_zero])
    rw [ema, emb, ← WithZero.exp_add, WithZero.exp_inj] at hab
    obtain rfl | rfl : m = 0 ∨ n = 0 := by omega
    · exact Or.inl (isUnit_intAt v (by rw [ema, WithZero.exp_zero]))
    · exact Or.inr (isUnit_intAt v (by rw [emb, WithZero.exp_zero]))
end GlobalTheory.CompanionTheory.Ar.Flat.LocModel
