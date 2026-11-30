-- Prove2me | solution 1 for PI.CntNotIntW.notIntAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:38:30.654147+00:00
-- url     : https://prove2.me/submissions/56a5b0b4-5794-4902-94c3-ef532dc05da5

import Mathlib
import Definitions.hex_72.hex_ff.Def_Formalism_PeriodIntegrals_CntLocalParts
import Definitions.hex_b8.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Reduce
import Theorems.hex_93.hex_a8.Thm_PI_CntNotIntW_nu_eq_zero_of_empty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.CntNotIntW
theorem _root_.solution (h : IntOnEZ) : PI.CntLocalParts.NotIntAll := by
  intro D δ M hA _L u u' hT F0 what₂ hR Z hZ
  obtain ⟨p, a, b, hn⟩ := hZ
  refine nu_eq_zero_of_empty (Tn u') F0 what₂ Z fun Λ hΛ => ?_
  rw [Set.eq_empty_iff_forall_notMem]
  intro F' hF'
  exact hn (h D δ M hA u u' hT F0 what₂ hR Λ hΛ Z F' hF' p a b)
end PI.CntNotIntW
