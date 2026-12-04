-- Prove2me | solution 1 for Formalism.L2.SG.RhoPf.massH_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:38:44.027481+00:00
-- url     : https://prove2.me/submissions/c8453b30-9988-4d2d-8059-62993f2ea38c

import Mathlib
import Definitions.hex_d6.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemLatGmap
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_a5.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RhoTieCHolds
import Theorems.hex_de.hex_df.Thm_Formalism_L2_SG_RhoPf_weight_eq
import Theorems.hex_9b.hex_2e.Thm_Formalism_L2_SG_RhoPf_cls_rel
import Theorems.hex_dd.hex_22.Thm_Formalism_L2_SG_RhoPf_cls_spec
import Theorems.hex_50.hex_a3.Thm_Formalism_L2_SG_RhoPf_cls_surj
import Theorems.hex_a4.hex_5b.Thm_Formalism_L2_SG_RhoPf_massCl_eq_sum
import Theorems.hex_14.hex_81.Thm_Formalism_L2_SG_RhoPf_massH_eq
import Theorems.hex_3a.hex_8a.Thm_Formalism_MainNotions_RadialRuleConsequences_weight_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RhoPf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
namespace Formalism.L2.SG.RhoPf
theorem _root_.solution (hR : IsRowReps D (X.Fu u) what₂) (hL : LatRowLat X u) (hI : LatInj X u) (hS : LatSurj X u) :
    Formalism.L2.SG.TypedSets.massH X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) (Formalism.L2.SG.TypedSets.frameOf X u) =
      Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) what₂ := by
  rw [massH_eq]
  exact massCl_eq_sum (gamR X u) (kR X u) what₂ (cls X u what₂) (wRow D (X.Fu u))
    (fun h => (cls_spec hR hL h).1) (cls_rel hR hL hI) (cls_surj hR hL hS) (weight_eq X u what₂ hR hL)
end Formalism.L2.SG.RhoPf
