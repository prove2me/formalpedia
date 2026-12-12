-- Prove2me | solution 1 for GlobalTheory.CovTop.LamCore.latW_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:22:46.601244+00:00
-- url     : https://prove2.me/submissions/f2e271d6-5f90-444c-8149-e4d9af921ea0

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_2a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupremumConstantLogBoundStatement
import Definitions.hex_ab.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogSupNormLossLeLinearInWeightStatement
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelLiftModuliLawsOfCore
import Definitions.hex_19.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerCharacterFrameThirdStatement
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_7d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHoldsStatement
import Definitions.hex_fe.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogPeriodEqKroneckerCharacterLogPeriodOfHostStatement
import Definitions.hex_34.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMaxSquaredBound
import Theorems.hex_b9.hex_bb.Thm_GlobalTheory_CovTop_LamCore_ne_bot_of_form
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ab.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx3_ks
import Theorems.hex_b0.hex_6a.Thm_GlobalTheory_AllWt_cuspW_wtZ
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.LamCore
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz) (i : Fin D.R.m)
set_option maxHeartbeats 1000000
namespace GlobalTheory.CovTop.LamCore
theorem _root_.solution (h : GramAt p i) : latW (p.T.U ((i : ℕ) + 1)) (Gk p i) ≠ ⊥ := by
  obtain ⟨-, -, hg, -, -, hs⟩ := h
  obtain ⟨y, -, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
  obtain ⟨n, b, hb, -, -, -, hsp⟩ := p.fw.ks i
  exact ne_bot_of_form (cuspW_wtZ _ _) hs (p.fw.e i) hb hsp hy
end GlobalTheory.CovTop.LamCore
