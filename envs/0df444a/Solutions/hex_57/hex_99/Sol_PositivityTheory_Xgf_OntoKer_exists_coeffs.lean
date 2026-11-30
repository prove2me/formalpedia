-- Prove2me | solution 1 for PositivityTheory.Xgf.OntoKer.exists_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:58:23.544129+00:00
-- url     : https://prove2.me/submissions/4afac0eb-8a26-4511-a1da-a2c28ebce3c6

import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Theorems.hex_1d.hex_b7.Thm_PositivityTheory_Xgf_OntoKer_span_top
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {P : D.La →+ (Fin g → ℂ)}
namespace PositivityTheory.Xgf.OntoKer
theorem _root_.solution (hP : IsPeriod D ty P) (b : Fin g → Bool) (a : ∀ k, PureType.lat hP (sgnRt H (b k))) (N : ℕ)
    (hN0 : 0 < N) (hN : ∀ y : D.La, N • y ∈ Submodule.span (OK H) (Set.range fun k => (a k : D.La))) (z : Fin g → ℂ) :
    ∃ c : Fin g → ℂ, z = ∑ k, c k • P (a k) := by
  have hz : z ∈ Submodule.span ℂ (Set.range fun k => P (a k)) := by rw [span_top hP b a N hN0 hN]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hz
  exact ⟨c, hc.symm⟩
end PositivityTheory.Xgf.OntoKer
