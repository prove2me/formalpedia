-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_eq_chartCell_0e11c7255772
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:53:44.854734+00:00
-- url     : https://prove2.me/submissions/a26404d1-3098-4afa-bc0f-ac2c4d44a035

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
theorem _root_.solution {J : KH.Cell K ι 0} {c : ∀ k, ι k} (hc : ∀ k, c k ∈ J.1 k) : J = chartCell c := by
  have hcard : ∀ k, (J.1 k).card = 1 := by
    intro k
    have h0 := (Finset.sum_eq_zero_iff.mp J.2.2) k (Finset.mem_univ k)
    have h1 := Finset.card_pos.mpr (J.2.1 k)
    omega
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hcard k)
  show J.1 k = {c k}
  have h := hc k
  rw [hi] at h ⊢
  rw [Finset.mem_singleton.mp h]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
