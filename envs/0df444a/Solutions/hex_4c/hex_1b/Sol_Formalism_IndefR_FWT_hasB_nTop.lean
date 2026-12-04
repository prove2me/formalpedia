-- Prove2me | solution 1 for Formalism.IndefR.FWT.hasB_nTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:24:15.194201+00:00
-- url     : https://prove2.me/submissions/58de9272-a637-4040-bbbf-0925fba8b64c

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_d2.hex_e8.Thm_Formalism_IndefR_FWT_hasB_iff
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA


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
namespace Formalism.IndefR.FWT
theorem _root_.solution (h : LawsJ T) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (i : Fin D.R.m) :
    HasB T.Q.c.F (Cu T κ i) (nTop T κ i) :=
  hasB_iff.2 ⟨h.cuspFD _ (inR i) _ _ (dom_wtA (κ i)), rfl⟩
end Formalism.IndefR.FWT
