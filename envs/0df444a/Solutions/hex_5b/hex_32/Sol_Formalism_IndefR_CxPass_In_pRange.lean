-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.pRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:13:27.828778+00:00
-- url     : https://prove2.me/submissions/018fed7a-df1c-4e35-87ba-f482923ab6b0

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_90.hex_54.Thm_Formalism_IndefR_CxPass_PassRep_cv_of_toF
import Theorems.hex_f0.hex_7a.Thm_Formalism_IndefR_CxPass_PassRep_range_eq_block
import Theorems.hex_1f.hex_ff.Thm_Formalism_IndefR_CxPass_PassRep_jt_spec
import Theorems.hex_18.hex_50.Thm_Formalism_IndefR_CxPass_PassRep_cv_epM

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
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution : I.PRange := by
  intro s H b
  cases b
  · exact range_eq_block (I.A.fam.R I.A.fam.base.μ0) I.A.fam.X H.ok.irr I.P0 I.ψ0 (I.X.zs.Z I.A.fam.base.μ0)
      (I.Jm false) (fun x => cv_of_toF _ ((jt_spec I H.h2g false I.A.fam.base.μ0).2 x))
      (I.epM I.P0 I.ψ0) (cv_epM I H I.P0 I.ψ0)
  · exact range_eq_block (I.A.fam.R I.A.fam.base.μ0) I.A.fam.X H.ok.irr I.P1 I.ψ1 (I.X.zs.Z I.A.fam.base.μ0)
      (I.Jm true) (fun x => cv_of_toF _ ((jt_spec I H.h2g true I.A.fam.base.μ0).2 x))
      (I.epM I.P1 I.ψ1) (cv_epM I H I.P1 I.ψ1)
end Formalism.IndefR.CxPass.In
