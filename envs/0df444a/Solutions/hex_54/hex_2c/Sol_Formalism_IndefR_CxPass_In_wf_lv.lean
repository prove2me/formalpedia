-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.wf_lv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:47:35.545158+00:00
-- url     : https://prove2.me/submissions/00f221cb-bfe4-408e-a926-7aacdfd6f1bc

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_ea.hex_0e.Thm_Formalism_IndefR_CxPass_In_side_lv
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_ae.hex_85.Thm_Formalism_L2_DIV_DefFam_side_WF
import Theorems.hex_38.hex_5a.Thm_Formalism_L2_DIV_FamIn_side_WF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
variable {I}
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution {s : ℕ} (h : I.Hyp s) (b : Bool) : (lv (faceOf I.A I.P0 I.ψ0 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) b).WF := by
  rw [side_lv]; exact I.A.side_WF h.ok _ _ _ h.stable h.inBlock h.sep
end Formalism.IndefR.CxPass.In
