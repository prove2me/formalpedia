-- Prove2me | solution 1 for GlobalTheory.HessForm.sesq_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:04:57.438141+00:00
-- url     : https://prove2.me/submissions/cf8b73ee-103e-425d-85bd-64a99a17f97f

import Mathlib
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
import Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivApplyEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula GlobalTheory.HodgeDomain
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HessForm
variable {ι : Type} [Fintype ι] {p q : ℕ}
namespace GlobalTheory.HessForm
theorem _root_.solution (B : Fl ι p q →L[ℝ] Fl ι p q →L[ℝ] ℝ) (ξ ζ : Pt ι p q) : sesq B ξ ζ = fn B ξ ζ := rfl
end GlobalTheory.HessForm
