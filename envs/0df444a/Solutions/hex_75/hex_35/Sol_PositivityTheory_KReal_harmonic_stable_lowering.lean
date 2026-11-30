-- Prove2me | solution 1 for PositivityTheory.KReal.harmonic_stable_lowering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:48:29.534161+00:00
-- url     : https://prove2.me/submissions/80e4b58b-971a-498f-88ca-0972a7e0e328

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_3b.hex_81.Thm_PositivityTheory_KReal_Harm_minus1_eq
import Theorems.hex_be.hex_29.Thm_PositivityTheory_KReal_Harm_first_lowering_commute_lowering
import Theorems.hex_b6.hex_f4.Thm_PositivityTheory_KReal_mem_harm1_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open Harm
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution {c d : Ix r s} (hcd : ¬ sameBlock c d) {g : Pol p q r s} (hg : g ∈ harm1 p q r s) :
    PI.FockOneDegW.lowOp (p := p) (q := q) c d g ∈ harm1 p q r s := by
  rw [mem_harm1_iff] at hg ⊢
  intro Z hZ
  have h := hg Z hZ
  rw [minus1_eq Z hZ] at h ⊢
  have e : ∀ a b, low1 a b (PI.FockOneDegW.lowOp (p := p) (q := q) c d g) =
      PI.FockOneDegW.lowOp (p := p) (q := q) c d (low1 a b g) :=
    fun a b => LinearMap.congr_fun (first_lowering_commute_lowering a b c d).eq g
  have h2 := congrArg (PI.FockOneDegW.lowOp (p := p) (q := q) c d) h
  simpa only [map_neg, map_sum, map_smul, map_zero, e] using h2
end PositivityTheory.KReal
