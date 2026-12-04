-- Prove2me | solution 1 for Formalism.MainNotions.RT.linkGLOBAL7_tied6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:46:27.091921+00:00
-- url     : https://prove2.me/submissions/9d1e48ed-91c9-4f60-90e1-9b5abe1d257f

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Theorems.hex_2f.hex_bc.Thm_Formalism_MainNotions_RT_linkGLOBAL7_tied6b
import Theorems.hex_4e.hex_9f.Thm_Formalism_MainNotions_RT_hI_tied
import Theorems.hex_99.hex_8a.Thm_Formalism_MainNotions_RT_hR_tied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Classical
variable {eps : ℝ}
namespace Formalism.MainNotions.RT
theorem _root_.solution (Fm : FamP eps) (Cabs CH C0 C5 : ℝ) (hCabs : 0 ≤ Cabs) (hCH : 0 < CH) (hC0 : 3 ≤ C0)
    (h2b : flipTwoThree.fam0 Fm StandardLattice.MassRatio₂) (h2v : flipTwoThree.fam0 Fm StandardLattice.BaseVolumeEqualsMass) (h3 : flipTwoThree.fam0 Fm StandardLattice.SigmaDegreeTwoSidedBoundOfGap)
    (hZa : flipTwoThree.FamilySlopeLowerOpenPart Fm) (hZb : flipTwoThree.FamilySlopeMaxOpenPart Fm C5)
    (tCV : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u))

    (tT : FamU Fm ConcreteFormsLevelZero)

    (hWT : ∀ (D : D7) (u : D.what₂.Word), FreeTT D u) (hμT : ∀ (D : D7) (u : D.what₂.Word), SlopeLineT D u)
    (hBT : ∀ (D : D7) (u : D.what₂.Word), SecondBranchIntegralityUnderForms D u) (hIT : ∀ (D : D7) (u : D.what₂.Word), IntegralityLevelZeroUnderForms D u)
    (hFT : ∀ (D : D7) (u : D.what₂.Word), FiSt0T D u) (hXT : ∀ (D : D7) (u : D.what₂.Word), CrossDia0T D u)
    (hUT : ∀ (D : D7) (u : D.what₂.Word), UnfAll0T D u) :
    TuSize Fm → LinkGLOBAL7 Fm Cabs CH C0 Cabs 0 :=
  linkGLOBAL7_tied6b Fm Cabs CH C0 C5 hCabs hCH hC0 h2b h2v h3 hZa hZb tCV tT hWT hμT hBT
    (hI_tied Fm tT hIT) (hR_tied Fm tT hFT hXT hUT)
end Formalism.MainNotions.RT
