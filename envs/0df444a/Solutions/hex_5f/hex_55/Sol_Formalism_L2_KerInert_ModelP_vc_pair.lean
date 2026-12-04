-- Prove2me | solution 1 for Formalism.L2.KerInert.ModelP.vc_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:10:36.711397+00:00
-- url     : https://prove2.me/submissions/6782164d-8627-4bc9-bf0b-dff0214d5d39

import Mathlib
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_2a.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoAll
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Theorems.hex_a7.hex_63.Thm_Formalism_L2_KerInert_ModelP_vc_gen
import Theorems.hex_6b.hex_66.Thm_Formalism_L2_KerInert_ModelP_g_W_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ModelP
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.ModelP
theorem _root_.solution (h5 : 5 ≤ p) (g g' : G1 p) (hOk : g.Ok) (hOk' : g'.Ok) (hl : g.lam = g'.lam) (hL : g.abelian₂ = g'.abelian₂) :
    let C := g.C * g'.C⁻¹
    ‖((C.u : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 ∧ ‖((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 ∧ ‖C.r‖ ≤ 1 ∧ ‖C.s‖ ≤ 1 ∧ ‖C.t‖ ≤ 1 := by
  intro C
  have hW := g_W_eq g g' hl hL
  obtain ⟨i1, i2, i3, -, -, hΔ⟩ := hOk.1
  obtain ⟨j1, j2, j3, -, -, hΔ'⟩ := hOk'.1
  refine vc_gen h5 g'.W j1 j2 j3 hΔ' C ?_ ?_ ?_ ?_
  · show ‖(C • g'.W).a₁‖ ≤ 1
    rw [← hW]; exact i1
  · show ‖(C • g'.W).a₂‖ ≤ 1
    rw [← hW]; exact i2
  · show ‖(C • g'.W).a₃‖ ≤ 1
    rw [← hW]; exact i3
  · show ‖(C • g'.W).Δ‖ = 1
    rw [← hW]; exact hΔ
end Formalism.L2.KerInert.ModelP
