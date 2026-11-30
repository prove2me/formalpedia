-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_p_smul_f33eee1ec6d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:16:15.595553+00:00
-- url     : https://prove2.me/submissions/0fcac44d-b45f-4e6a-a27e-c4b2aa37ec4a

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
variable {y p}
variable (y)
variable (p)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution (I : ∀ k, Finset (ι k))
    (x : LocalizedModule (KH.cellMon ℤ I) (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ)) :
    redLoc y p I ((p : ℤ) • x) = 0 := by
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul (MRingOver (ZMod p) ι)]
  have h : (((p : ℤ)) : MRingOver (ZMod p) ι) = 0 := by
    rw [Int.cast_natCast, ← map_natCast C, ZMod.natCast_self, map_zero]
  rw [h, zero_smul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
