-- Prove2me | solution 1 for GlobalTheory.CompHt.Test.valL_vw_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:28.346933+00:00
-- url     : https://prove2.me/submissions/4a5a743e-4f6f-44af-9f4d-9292fc18559f

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero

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
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.Test
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt GlobalTheory.CompHt
open scoped ENNReal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
variable (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
namespace GlobalTheory.CompHt.Test
theorem _root_.solution (G : WTZ E) (v : Rul Xo c → EReal) (h : depth_vw U G v = ⊤) (τ : ℕ) (t : Rul Xo c) :
    valL_vw U G (τ + 1) v t = ⊥ := by
  rw [valL_vw, h, EReal.mul_top_of_pos (by exact_mod_cast Nat.succ_pos τ), EReal.sub_top]
end GlobalTheory.CompHt.Test
