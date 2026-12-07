-- Prove2me | solution 1 for DiscreteGroups.T1.G.ldet_ratH_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:52:55.059193+00:00
-- url     : https://prove2.me/submissions/22d0a819-4058-4220-9f2e-3ef9a733e0ea

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_ab.hex_44.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegralMulRightFd
import Theorems.hex_41.hex_c0.Thm_DiscreteGroups_T1_G_logAbs_det_mul
import Theorems.hex_7a.hex_6c.Thm_DiscreteGroups_T1_G_logAbs_ratGL
import Theorems.hex_a1.hex_12.Thm_DiscreteGroups_T1_G_fst_ratH
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G
theorem _root_.solution (γ : ratH E n 0) (x : H E n 0) : ldet ((γ : H E n 0) * x) = ldet x := by
  obtain ⟨γ₁, h1⟩ := fst_ratH γ
  show logAbs ((γ : H E n 0).1 * x.1).val.det = logAbs x.1.val.det
  rw [h1, logAbs_det_mul, logAbs_ratGL, zero_add]
end DiscreteGroups.T1.G
