-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.TieModel.ratio_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:32.558575+00:00
-- url     : https://prove2.me/submissions/483fb7b8-c429-458f-917b-49456d8b73a6

import Mathlib
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_30.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulVecEqOfBasis
import Theorems.hex_3a.hex_5b.Thm_GlobalTheory_BigTop_Fun_TieModel_inUse
import Theorems.hex_43.hex_1d.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_const
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_67.hex_1a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_const
import Theorems.hex_e7.hex_52.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_const
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3d.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_const
import Theorems.hex_d9.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_const
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b2.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_ratio
import Theorems.hex_1c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_36.hex_79.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_const
import Theorems.hex_5f.hex_20.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const
import Theorems.hex_b7.hex_96.Thm_Formalism_GM_GammaExpansion_IsPD_const
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_b1.hex_e7.Thm_GlobalTheory_EX_NuAt_ratio
import Theorems.hex_cb.hex_0e.Thm_GlobalTheory_FunObj_IsSqOf_rq_mul
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_99.hex_68.Thm_GlobalTheory_Mem_PosDirichlet_const
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_b1.hex_21.Thm_GlobalTheory_RowTest_Choice_IsBase_c_eq
import Theorems.hex_da.hex_83.Thm_GlobalTheory_RowTest_cTot_ne_zero_iff
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_RowTest_ratio_eq_prod
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_5a.hex_45.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_const
import Theorems.hex_53.hex_98.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_const
import Theorems.hex_71.hex_b7.Thm_ReciprocityTheory_PGsh_Ainf_c_eq
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.TieModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
variable {p : PtAt ex Csz} {CF : ℝ}
namespace GlobalTheory.BigTop.Fun.TieModel
theorem _root_.solution {d : FunIn p CF} {a : SlopeTestRemainingChoices p d.G d.W d.n} (h : TieAt d a) (t : Tup p) :
    cTot a.ch p.P.A3.A.μ0 ≠ 0 ∧ D.what₂.embLL (∏ ij, d.rq t ij) = ratio a.ch t := by
  have h0 : ∀ i j, a.ch.c i j p.P.A3.A.μ0 ≠ 0 := fun i j => by
    obtain ⟨c, c0, hc⟩ := h.sq.ratio (i, j)
    have := hc _ (Or.inl rfl)
    rwa [h.ok.is.toIsBase.c_eq this.1 this.2.1]
  refine ⟨(cTot_ne_zero_iff _ _).2 h0, ?_⟩
  rw [ratio_eq_prod, map_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  exact eq_div_of_mul_eq (h0 i j)
    (IsSqOf.rq_mul h.sq (ij := (i, j)) (inUse p t) (h.ok.is.const i j _) (h.ok.is.const i j t))
end GlobalTheory.BigTop.Fun.TieModel
