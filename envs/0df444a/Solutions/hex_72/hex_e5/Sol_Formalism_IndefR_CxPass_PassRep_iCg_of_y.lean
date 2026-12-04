-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep.iCg_of_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:47:39.284598+00:00
-- url     : https://prove2.me/submissions/ad9b5079-eefe-4c65-8a77-ea515e9d6bcc

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_11.hex_72.Thm_Formalism_IndefR_CxPass_PassRep_iC_cpt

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
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.PassRep
theorem _root_.solution {s : ℕ} (H : I.Hyp s) (g : G) (x y : Fin I.Sg.D → K)
    (hy : I.cg.toR I.X.zs false I.A.fam.base.μ0 y =
      (I.A.fam.R I.A.fam.base.μ0).r g (I.cg.toR I.X.zs false I.A.fam.base.μ0 x)) :
    I.iCg (cpt I.A.fam.base.v0.embedding y) = I.gE g (I.iCg (cpt I.A.fam.base.v0.embedding x)) :=
  (iC_cpt I.X I.cg false _ y).trans ((congrArg (fun f => I.X.Θ I.A.fam.base.μ0 (I.X.jR I.A.fam.base.μ0 f)) hy).trans
    ((H.gequiv _ g _).trans (congrArg (I.gE g) (iC_cpt I.X I.cg false _ x).symm)))
end Formalism.IndefR.CxPass.PassRep
