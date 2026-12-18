-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.GridModel.gridPin_of_fit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T08:58:20.184716+00:00
-- url     : https://prove2.me/submissions/3a6da4dc-203f-4c16-9c56-3534bc3ed285

import Mathlib
import Definitions.hex_5d.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistGrid
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistOfGrid
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_2b.hex_d4.Thm_GlobalTheory_EX_OB_Over_field
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_EX_Pt_From_field
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_08.hex_7c.Thm_GlobalTheory_KeyRoot_Descent_field
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.GridModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.Links NumberField IsDedekindDomain GlobalTheory.ChiGrid GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR GlobalTheory.BigTop
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
namespace GlobalTheory.HeightCounting.Up.GridModel
theorem _root_.solution (p : PtAt ex Csz) {CF : ℝ} {G : Grid p CF} (h : GridFit p G) : GridPin D p.R.toRealDat.toLevCh CF L.sc.b :=
  ⟨G, h.field, h.list⟩
end GlobalTheory.HeightCounting.Up.GridModel
