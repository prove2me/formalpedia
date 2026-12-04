-- Prove2me | solution 1 for Formalism.L2.KerInert.Dict.phWAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:05:53.415368+00:00
-- url     : https://prove2.me/submissions/96524e23-1cc8-447b-a632-e3462588c45d

import Definitions.hex_7c.hex_08.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBeW
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_90.hex_3f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeWInertOfSigma
import Theorems.hex_6d.hex_1e.Thm_Formalism_L2_KerInert_Dict_kur_of_Wp
import Theorems.hex_3f.hex_6c.Thm_Formalism_L2_KerInert_Dict_coefWf_phW
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d8.hex_cf.Thm_Formalism_L2_KerInert_Dict_formal_phase_agree
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Dict
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Dict
theorem _root_.solution (hS : SigmaCurveInert) : PhWAll := by
  intro D p _ cc δ g hA h5 hI hW
  obtain ⟨s2, hs, hR⟩ := hS D p cc δ g hA h5 hI hW
  rw [formal_phase_agree p g s2 hA.2.2.2.2 hR]
  obtain ⟨w1, w2, w3, w4, w6⟩ := hW
  exact coefWf_phW g.W (kur_of_Wp w1) (kur_of_Wp w2) (kur_of_Wp w3) (kur_of_Wp w4) (kur_of_Wp w6) hs
end Formalism.L2.KerInert.Dict
