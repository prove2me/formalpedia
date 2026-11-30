-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_evW___a22b3c58d1a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:26:07.787683+00:00
-- url     : https://prove2.me/submissions/ded13e1f-f954-4751-ab90-b3d28a657608

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Theorems.hex_a3.hex_27.Thm_P2M_Formalism_L2_Pj_evL___f07bb4ce1da5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la}
variable (hs : ∀ ζ, SecPt ζ (y ζ))
namespace Formalism.L2.Pj
theorem _root_.solution (ζ : PtsG G la) (x : Lw (xplus X E hM) la G.w) : evL hs ζ (ιW hs x) = (hs ζ).lift x :=
  evL_ι hs ζ x
end Formalism.L2.Pj
