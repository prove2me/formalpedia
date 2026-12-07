-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.TieModel.exists_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:54.592931+00:00
-- url     : https://prove2.me/submissions/707e07ea-21f9-42d0-80ea-fdbb7cade86d

import Mathlib
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_30.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulVecEqOfBasis
import Theorems.hex_7f.hex_7e.Thm_GlobalTheory_BigTop_Fun_TieModel_mulVec_eq_of_basis
import Theorems.hex_43.hex_1d.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_const
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_67.hex_1a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_const
import Theorems.hex_e7.hex_52.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_const
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3d.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_const
import Theorems.hex_d9.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_const
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_1c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_36.hex_79.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_const
import Theorems.hex_5f.hex_20.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_b7.hex_96.Thm_Formalism_GM_GammaExpansion_IsPD_const
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_05.hex_76.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_rp
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_3b.hex_77.Thm_GlobalTheory_FunObj_exists_isSqOf
import Theorems.hex_37.hex_73.Thm_GlobalTheory_FunObj_exists_isTestLat
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_99.hex_68.Thm_GlobalTheory_Mem_PosDirichlet_const
import Theorems.hex_c9.hex_34.Thm_GlobalTheory_NormSum_IntSt_norms
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_5a.hex_45.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_const
import Theorems.hex_53.hex_98.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_const
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
theorem _root_.solution {G : Grid p CF} {W : G.Weil} (hW : W.Over p.R.toRealDat) {n : ℕ} (a : SlopeTestRemainingChoices p G W n) (ha : a.OK)
    (hS : ∀ t i, a.ch.S.SumOK t (a.ch.Phi i)) (hR : ∀ t x i, vK a.ch t x i ∈ Set.range D.what₂.embLL)
    (hc : ∀ i j t, SquareNonzero W a.S.B a.rm t i j ∧ a.c i j t ≠ 0)
    (hr : ∀ i j t, sqRatio a.ch i j t ∈ Set.range D.what₂.embLL)
    (hB : BottomsWith G p.P.A3.A.μ0 fun _ => True)
    (h3 : ∀ (ij : Sq D) (s : ℕ), 1 ≤ s → s ≤ SqNum.halfRank D ij.1 ij.2 → ∃ zd g n,
      SqNum.IsTorVal G p.P.A3.A.μ0 ij.1 ij.2 s zd g ∧ SqNum.IsDenom G ij.1 ij.2 s n ∧ {l | l.Prime ∧ n l ≠ 0}.Finite)
    (h4 : ∃ dl, SqNum.IsIntExp G CF dl) : ∃ d : FunIn p CF, d.G = G ∧ Comparison₂ p CF d := by
  obtain ⟨X', M, hM⟩ := exists_isTestLat G a.rp n a.e
  choose v hv using hR
  choose r hr using hr
  obtain ⟨dl, h4⟩ := h4
  obtain ⟨δ, t0, hB⟩ := ha.sq.norms hB
  choose P P' hP hP1 hP2 using hB
  choose zA hA using hP1
  choose zA' hA' using hP2
  have h5 : {w | p.R.mu w ≠ p.P.A3.A.μ0}.Finite :=
    p.R.twPl.finite_toSet.subset fun w hw => by_contra fun h => hw (p.charW.tup.mu_off w h)
  obtain ⟨zT, zTd, gT, ch, N0, Sd, Se, Bw, hq⟩ := exists_isSqOf (W := W) (B := a.S.B) (ρ := a.rm) (C := CF) (μ := p.R.mu)
    (rq := fun t ij => r ij.1 ij.2 t) (zA := zA) (zA' := zA') (dl := dl)
    (fun ij => ⟨a.c ij.1 ij.2, (hc _ _ _).2, fun t _ => ⟨(hc _ _ t).1, ha.is.const _ _ t, by
      rw [hr]; exact div_mul_cancel₀ _ (hc _ _ _).2⟩⟩)
    ⟨δ, t0, fun ij => ⟨P ij, P' ij, hP ij, hA ij, hA' ij⟩⟩ h3 h4 h5
  exact ⟨⟨G, W, hW, n, X', M, fun t => Matrix.of fun i k => v t (eV0 p t (Pi.single k 1)) i, fun t ij => r ij.1 ij.2 t, dl, Sd, Se,
    N0, zA, zA', zT, zTd, gT, ch, Bw⟩, rfl, a, ha, hM,
    fun t _ x i => mulVec_eq_of_basis a t (hS t) _ (fun i k => hv _ _ _) x i, hq⟩
end GlobalTheory.BigTop.Fun.TieModel
