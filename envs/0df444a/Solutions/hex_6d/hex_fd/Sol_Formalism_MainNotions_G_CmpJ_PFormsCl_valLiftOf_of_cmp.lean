-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PFormsCl.valLiftOf_of_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:29:07.095009+00:00
-- url     : https://prove2.me/submissions/e51a417b-9790-433a-ad90-a08c4dde1dc5

import Definitions.hex_4e.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypInvLe
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
import Theorems.hex_e7.hex_9c.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_formsOnClassOf_holds
import Theorems.hex_d1.hex_45.Thm_Formalism_MainNotions_G_CmpJ_PInvLe_valLiftOf_of
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PFormsCl
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms MvPolynomial NumberField IsDedekindDomain
open Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
namespace Formalism.MainNotions.G.CmpJ.PFormsCl
theorem _root_.solution (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) (h2 : CmpLiftOf S e) : ValLiftOf S e :=
  valLiftOf_of S e (formsOnClassOf_holds S) h2
end Formalism.MainNotions.G.CmpJ.PFormsCl
