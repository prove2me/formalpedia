-- Prove2me | solution 1 for Formalism.IndefR.FWT.good_resC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:36:11.666842+00:00
-- url     : https://prove2.me/submissions/b100c904-b1a4-44a2-b6e2-d5e0148469e3

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D)
variable [Algebra T.Q.c.F D.what₂.LL]
namespace Formalism.IndefR.FWT
theorem _root_.solution {σ : D.what₂.LL →+* ℂ} (h : ¬ GoodEmb T.Q.c (res T σ)) : GoodEmb T.Q.c (resC T σ) := by
  have := goodEmb_goodOf T.Q.c (res T σ)
  rwa [goodOf, if_neg h] at this
end Formalism.IndefR.FWT
