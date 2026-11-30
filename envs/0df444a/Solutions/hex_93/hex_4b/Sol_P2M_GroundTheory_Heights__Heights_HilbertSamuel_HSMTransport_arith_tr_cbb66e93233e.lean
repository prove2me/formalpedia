-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_arith_tr_cbb66e93233e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:19:26.773519+00:00
-- url     : https://prove2.me/submissions/6ba23163-7dae-4427-aa25-199b288d74b6

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
import Theorems.hex_11.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_X_mem_coordIdeal_iff
import Theorems.hex_22.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isHorizontal_coordIdeal
import Theorems.hex_d5.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomogIdeal_coordIdeal
import Theorems.hex_8e.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_eq_zero_iff
import Theorems.hex_01.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_coordIdeal_isPrime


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] [DecidableEq (Ix κ)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
theorem _root_.solution (hK : KrullDimMatAct.Statement) (d : HSMDatum D Ω κ) {B B' : Matrix (Ix κ) (Ix κ) ℚ}
    (hB : IsInvMat B) (hB'B : B' * B = 1) : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ (matAct B d.x)) (D + 1) := by
  obtain ⟨hne, ⟨_, _, hrel⟩, _, hdim⟩ := d.arith
  refine ⟨hne, ⟨coordIdeal_isPrime ℤ _, isMultiHomogIdeal_coordIdeal _, ?_⟩, isHorizontal_coordIdeal _, ?_⟩
  · intro k
    obtain ⟨i, hi⟩ := hrel k
    have hx : d.x ≠ 0 := fun h => hi ((X_mem_coordIdeal_iff d.x _).mpr (by rw [h]; rfl))
    have hAx : matAct B d.x ≠ 0 := fun h => hx ((matAct_eq_zero_iff hB'B d.x).mp h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hAx
    obtain ⟨⟨⟩, j⟩ := j
    refine ⟨j, ?_⟩
    rw [X_mem_coordIdeal_iff]
    cases k
    exact hj
  · rw [← hdim]
    exact hK Ω (Ix κ) d.x B hB
end GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
