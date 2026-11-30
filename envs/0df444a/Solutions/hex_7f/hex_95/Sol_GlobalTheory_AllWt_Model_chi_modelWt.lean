-- Prove2me | solution 1 for GlobalTheory.AllWt.Model.chi_modelWt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:51:06.843526+00:00
-- url     : https://prove2.me/submissions/5a86c4cf-284b-445e-b5f6-2f53af5aa049

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CanonicalExponents
import Theorems.hex_13.hex_28.Thm_GlobalTheory_AllWt_Model_modelWt_eq_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AllWt GlobalTheory.AllWt.Model
open NumberField IsDedekindDomain MeasureTheory Module
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
namespace GlobalTheory.AllWt.Model
theorem _root_.solution {σ : c.F →+* ℂ} (U : Unf Xo c σ r)
    (h : ∀ a n, Dom a n → ∀ k, ∀ γ ∈ (U.X k).Γ, (U.X k).χ (laU U a n k) γ = 1)
    (G : WTZ E) (hG : Even G.2) (k : U.Comp) : ∀ γ ∈ (U.X k).Γ, (U.X k).χ (modelWt U G k) γ = 1 := by
  intro γ hγ
  obtain ⟨a, n, a', n', h1, h2, h3⟩ := modelWt_eq_sub U G hG
  have := h a' n' h2 k γ hγ
  rwa [h3, (U.X k).χ_add _ _ γ hγ, h a n h1 k γ hγ, mul_one] at this
end GlobalTheory.AllWt.Model
