-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.sesq_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:10:34.651024+00:00
-- url     : https://prove2.me/submissions/7bfe6a99-3b39-40ec-86d9-1916a5cebeb5

import Definitions.hex_47.hex_97.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SesqSesquilinearSkewHermitian
import Definitions.hex_14.hex_5c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_TraceIntegralOfCodifferent
import Theorems.hex_3c.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Fl_trace_integral_of_codifferent
import Theorems.hex_ad.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Fl_Datum_EF_antisymm
import Theorems.hex_85.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Fl_eq_of_trace_pairing_eq
import Theorems.hex_70.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Fl_trace_mul_sesq_eq_form
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Fl
theorem _root_.solution (D : Datum H) :
    (∀ y, (∀ x, sesq D x y = 0) → y = 0) ∧ ∀ f : D.La →ₗ[𝓞 E] E,
      (∀ δ ∈ differentIdeal ℤ (𝓞 E), ∀ x, ∃ b : 𝓞 E, (δ : E) * f x = b) → ∃ y, ∀ x, f x = sesq D x y := by
  refine ⟨fun y hy => ?_, fun f hf => ?_⟩
  · apply D.unimod.1
    ext x
    have h1 := trace_mul_sesq_eq_form D 1 x y
    rw [hy x, mul_zero, map_zero, one_smul] at h1
    rw [map_zero, LinearMap.zero_apply, Datum_EF_antisymm, neg_eq_zero]
    exact_mod_cast h1.symm
  · choose n hn using fun x => trace_integral_of_codifferent (hf · · x) 1
    have hadd : ∀ x x', n (x + x') = n x + n x' := by
      intro x x'
      have := hn (x + x')
      rw [map_add, add_mul, map_add, ← hn x, ← hn x'] at this
      exact_mod_cast this
    let φ : D.La →+ ℤ := AddMonoidHom.mk' n hadd
    obtain ⟨w, hw⟩ := D.unimod.2 φ.toIntLinearMap
    refine ⟨-w, fun x => eq_of_trace_pairing_eq fun c => ?_⟩
    rw [trace_mul_sesq_eq_form, map_neg, Datum_EF_antisymm, neg_neg]
    have hwx : D.EF w (c • x) = n (c • x) := by rw [hw]; rfl
    rw [hwx, hn, map_smul]
    simp [Algebra.smul_def]
end GlobalTheory.CompanionTheory.Ar.Fl
