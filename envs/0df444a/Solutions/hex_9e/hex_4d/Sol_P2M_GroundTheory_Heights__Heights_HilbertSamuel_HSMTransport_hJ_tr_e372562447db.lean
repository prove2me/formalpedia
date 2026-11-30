-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_hJ_tr_e372562447db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:59:02.362542+00:00
-- url     : https://prove2.me/submissions/46c2cb26-d5b5-4bba-b254-d55957ac5c9f

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
import Theorems.hex_3c.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_mem_mcPts_map_iff_f85e166708b4
import Theorems.hex_0f.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_matAct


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
theorem _root_.solution (d : HSMDatum D Ω κ) {B B' : Matrix (Ix κ) (Ix κ) ℚ} (hBB' : B * B' = 1) (hB'B : B' * B = 1)
    {c : ℕ} (hc : c ≠ 0) {M : Ix κ → Ix κ → ℤ} (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (z : Ix κ → ℂ) :
    matActC B z ∈ mcPts (ι := GlobalTheory κ) (d.J.map (subZ M)) ↔ z ∈ mcPts (ι := GlobalTheory κ) d.J := by
  rw [mem_mcPts_map_iff d.R.homog hBB' hc hM, show matActC B' (matActC B z) = z from matAct_matAct hB'B z]
end GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
