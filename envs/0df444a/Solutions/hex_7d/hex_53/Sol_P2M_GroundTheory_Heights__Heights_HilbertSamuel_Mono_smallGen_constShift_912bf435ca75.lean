-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallGen_constShift_912bf435ca75
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:21.380288+00:00
-- url     : https://prove2.me/submissions/0126bd4e-e0b0-4071-91e9-d942148ead99

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Theorems.hex_d4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_constShift_a_65b943440d1d
import Theorems.hex_59.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_constShift_h_602a22c4e417
import Theorems.hex_49.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_constShift_d656a3f6555d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
theorem _root_.solution {P0 : Ideal (MRing ι)} {y : (Σ k, ι k) → Ω} {D : ℕ} {L : HermLine ι}
    (h : IsSmallGeneratedDatum P0 y D L) {t : ℝ} (ht : t ≤ 0) :
    IsSmallGeneratedDatum P0 y D (HermLine.constShift L t) := by
  obtain ⟨q, w, hw, hgen, hsmall⟩ := h.gen
  refine ⟨h.normalForm_baseLattice_le_dualSpan_sup_line, semipos_constShift h.semipos t, ?_, ⟨q, w, ?_, ?_, fun j => ?_⟩⟩
  · rw [constShift_a]
    exact h.deg_pos
  · rw [constShift_a]
    exact hw
  · rw [constShift_a]
    exact hgen
  · intro dg dh g hh z hg hhh hd he hz
    rw [constShift_a] at hd
    have h1 := hsmall j dg dh g hh z hg hhh hd he hz
    rw [constShift_h, pow_one]
    rw [pow_one] at h1
    have hL := (L.pos z hz.1).le
    have he1 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    nlinarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
