-- Prove2me | solution 1 for GlobalTheory.CovTop.WtShape.ent_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:03:59.737464+00:00
-- url     : https://prove2.me/submissions/d60134a5-f7e3-46c3-b0a3-ddf68165cdbe

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_41.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterPrecisionLeLengthAndRank
import Definitions.hex_78.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EntRCloudSub
import Theorems.hex_b2.hex_8a.Thm_Formalism_BasicNotions_DV_eQ_cast
import Theorems.hex_fe.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x6_ent
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_cc.Thm_GlobalTheory_CovTop_WtShape_eQ_succ
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtShape
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P)
namespace GlobalTheory.CovTop.WtShape
theorem _root_.solution (i : Fin D.R.m) (t : D.what₂.Tau) (n : ℕ) : ((ent D i t n : ℚ) : ℝ) = entR D i t n := by
  unfold ent entR sgR
  rw [← DV.eQ_cast, eQ_succ]
  split_ifs <;> push_cast <;> ring
end GlobalTheory.CovTop.WtShape
