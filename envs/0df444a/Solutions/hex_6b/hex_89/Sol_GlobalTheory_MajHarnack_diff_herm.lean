-- Prove2me | solution 1 for GlobalTheory.MajHarnack.diff_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:03:42.963848+00:00
-- url     : https://prove2.me/submissions/09da2d08-bca8-43d5-b2ea-355bea3589dc

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.MajHarnack
theorem _root_.solution {s : Set ℂ} {x : ℂ → Frame X.Ψ r} (hx : DifferentiableOn ℂ x s) (τ : X.Ψ)
    (a : Fin X.p0) (v : Fin r → ℂ) :
    DifferentiableOn ℂ (fun z => hermC τ.1 X.Gm (X.colP (x z) τ a) v) s := by
  unfold hermC
  refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
  refine DifferentiableOn.mul_const (DifferentiableOn.mul_const ?_ _) _
  exact differentiableOn_pi.mp (differentiableOn_pi.mp (differentiableOn_pi.mp hx τ) i) _
end GlobalTheory.MajHarnack
