-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeCptTest.rootLat_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:55:01.380987+00:00
-- url     : https://prove2.me/submissions/715335dd-4128-4e0d-97c9-5c1260cd68e4

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeCptTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
namespace GlobalTheory.CompanionTheory.Ar.HodgeCptTest
theorem _root_.solution {𝔐 : HodgeCpt Y S y} (Fl : 𝔐.Flag) (r) (q : Cpt 𝔐.ξ) (t : Ω)
    (ht : ((𝔐.V (HodgeCpt.rootIdx D r).1).gr (Fl.b (HodgeCpt.rootIdx D r).1) (HodgeCpt.rootIdx D r).2).IsGenAt q t) :
    (Fl.rootLat r).IsGenAt q (t ^ HodgeCpt.rootSgn D r) := by
  refine ⟨zpow_ne_zero _ ht.1, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    have h := hs ()
    have e : Submodule.span (regAt 𝔐.ξ q) {s ()} = Submodule.span (regAt 𝔐.ξ q) {t} := h.2.symm.trans ht.2
    have a1 : s () ∈ Submodule.span (regAt 𝔐.ξ q) {t} := e ▸ Submodule.mem_span_singleton_self _
    have a2 : t ∈ Submodule.span (regAt 𝔐.ξ q) {s ()} := e ▸ Submodule.mem_span_singleton_self _
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp a1
    obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp a2
    simp only [Finset.univ_unique, Finset.prod_singleton, SetLike.mem_coe]
    refine Submodule.mem_span_singleton.mpr ?_
    unfold HodgeCpt.rootSgn
    split_ifs
    · exact ⟨u, by simpa using hu⟩
    · refine ⟨v, ?_⟩
      have hv' : (v : Ω) * s () = t := hv
      have h0 := h.1
      have h1 := ht.1
      show (v : Ω) * t ^ (-1 : ℤ) = s () ^ (-1 : ℤ)
      rw [zpow_neg_one, zpow_neg_one, ← hv']
      have : (v : Ω) ≠ 0 := by rintro hv0; rw [hv0, zero_mul] at hv'; exact h1 hv'.symm
      field_simp
  · refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨fun _ => t, fun _ => ht, by simp⟩
end GlobalTheory.CompanionTheory.Ar.HodgeCptTest
