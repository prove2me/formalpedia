-- Prove2me | solution 1 for GlobalTheory.MaxCusp.finrank_hermSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:13:44.87987+00:00
-- url     : https://prove2.me/submissions/63e92543-be2e-42ba-83b7-12f67e02e09f

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable (ι : Type) (d : ℕ)
namespace GlobalTheory.MaxCusp
theorem _root_.solution [Fintype ι] : finrank ℝ (hermSub ι d) = d * d * Fintype.card ι := by
  rw [(hermEquiv ι d).finrank_eq]
  simp [Module.finrank_pi_fintype]
  ring
end GlobalTheory.MaxCusp
