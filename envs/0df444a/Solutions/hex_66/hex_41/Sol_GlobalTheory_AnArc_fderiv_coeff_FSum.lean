-- Prove2me | solution 1 for GlobalTheory.AnArc.fderiv_coeff_FSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T11:57:46.405273+00:00
-- url     : https://prove2.me/submissions/259ebf7b-5ffb-4465-8f22-25fe2b3c3dc2

import Mathlib
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_a2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SummableExpNegSumAbs
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Theorems.hex_93.hex_02.Thm_GlobalTheory_AnArc_coeff_FSum
import Theorems.hex_ff.hex_29.Thm_GlobalTheory_AnArc_differentiable_term


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
open GlobalTheory.AnArc
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
variable {A} {T₀ : ℝ} (hT : A.IsConvLine T₀) {j : ℕ} {α : A.X} {th : (Fin A.gB → ℂ) → ℂ}
include hT
variable [NeZero j]
omit hT
namespace GlobalTheory.AnArc
theorem _root_.solution (h : Differentiable ℂ th) (n : ℤ) (v v₀ : A.V) :
    fderiv ℂ (fun v => (A.FSum j α th v).coeff n) v v₀ = ∑ μ ∈ A.level j α n, fderiv ℂ (A.term j α th μ) v v₀ := by
  simp only [coeff_FSum]
  rw [fderiv_fun_sum fun μ _ => A.differentiable_term j α h μ v, sum_apply]
end GlobalTheory.AnArc
