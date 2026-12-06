-- Prove2me | solution 1 for GlobalTheory.T.flatSection_ne_zero_at_numberField_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:05:22.701675+00:00
-- url     : https://prove2.me/submissions/e1353abf-f642-4283-9e2a-10c1b53cb13e

import Mathlib
import Definitions.hex_d6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionNeZeroAtNumberFieldPoint
import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_71.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionNeZeroAtNumberFieldPointStatement
import Theorems.hex_5b.hex_f0.Thm_GlobalTheory_FlatPointNe_evR_sig_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ), Laws U x → ∀ (Z : Comp Xo c) (τ : Psi H) (s : ArchSec U x Z (flatWt Dw τ)) (K : Type) [Field K] [NumberField K] [Algebra c.F K] (y : FrPt Xo c K), LiesOn Z y → evR Xo c s.sig y ≠ 0 := by
  first | exact @GlobalTheory.FlatPointNe.evR_sig_ne_zero | exact GlobalTheory.FlatPointNe.evR_sig_ne_zero | (intros; apply GlobalTheory.FlatPointNe.evR_sig_ne_zero <;> assumption)
end _root_.GlobalTheory.T
