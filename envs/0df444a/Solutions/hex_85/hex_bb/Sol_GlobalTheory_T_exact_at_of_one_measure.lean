-- Prove2me | solution 1 for GlobalTheory.T.exact_at_of_one_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T04:58:59.789317+00:00
-- url     : https://prove2.me/submissions/e4087122-07c9-4fb2-91b9-957ceb701a88

import Mathlib
import Definitions.hex_e1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAtOfOneMeasure
import Mathlib
import Definitions.hex_a1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasAtOf
import Definitions.hex_6f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAtOfOneMeasureStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_c0.hex_42.Thm_GlobalTheory_CovTop_MeasRd_exactAt_of_rows
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open Formalism.MainNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz), p.Rows → GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.OneMeasure D → ∀ i : Fin D.R.m, ExactAt p i := by
  first | exact @GlobalTheory.CovTop.MeasRd.exactAt_of_rows | exact GlobalTheory.CovTop.MeasRd.exactAt_of_rows | (intros; apply GlobalTheory.CovTop.MeasRd.exactAt_of_rows <;> assumption)
end _root_.GlobalTheory.T
