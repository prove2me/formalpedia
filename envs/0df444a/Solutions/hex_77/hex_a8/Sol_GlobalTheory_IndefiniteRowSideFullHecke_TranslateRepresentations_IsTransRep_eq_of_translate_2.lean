-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.IsTransRep.eq_of_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:58.601765+00:00
-- url     : https://prove2.me/submissions/3783b9c4-2fcb-4f83-9db8-120eda0146a7

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Theorems.hex_85.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TranslateRepresentations_IsTranslate_unique
import Theorems.hex_cc.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TranslateRepresentations_IsTransRep_unique
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank)
variable {V β L}
namespace GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations
namespace IsTransRep
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {G : Type} [Group G]
    {eG : G ≃* G0 L.Pg L.r} {M : HMod (Bridge.Gf V → W)} (hM : Function.Injective M.e) {ρ : Representation ℂ G M.H}
    (h : IsTransRep V β L eG M ρ) {g : G} {x x' : M.H} (hx : IsTranslate V β L (eG g) (M.e x) (M.e x')) : x' = ρ g x :=
  hM (hx.unique (h g x))
end IsTransRep
end GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations
