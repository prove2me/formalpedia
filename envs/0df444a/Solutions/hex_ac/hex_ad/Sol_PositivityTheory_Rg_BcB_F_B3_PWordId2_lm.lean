-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.B3.PWordId2.lm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:57:25.525409+00:00
-- url     : https://prove2.me/submissions/e7bee36d-0994-414b-876d-8bef62ed7c74

import Definitions.hex_37.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_Lt
import Definitions.hex_c1.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_UnitaryAdjointHolds
import Definitions.hex_5f.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PuSphHecke
import Definitions.hex_ec.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_Imports
import Definitions.hex_7a.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingWordOf
import Definitions.hex_10.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_WaAtPlaceLs
import Theorems.hex_c1.hex_2e.Thm_PositivityTheory_Rg_BcB_F_B3_PWordId2_wa_mu_unit
import Theorems.hex_fa.hex_9f.Thm_PositivityTheory_Rg_BcB_F_B3_PWordId2_wa_good
import Theorems.hex_31.hex_c9.Thm_PositivityTheory_Rg_BcB_F_B3_PWordId2_count_ls
import Theorems.hex_b3.hex_64.Thm_PositivityTheory_Rg_BcB_F_B3_PWordId2_sph_eq
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b8.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_T_ne
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_c6.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_T_ne
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_c5.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B3
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_a4.hex_f6.Thm_GlobalTheory_HeightCounting_Blocks_FrobFam_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_33.hex_8d.Thm_GlobalTheory_RowPar_FrobFam_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_fc.hex_7e.Thm_GlobalTheory_Square_IsAwayUnit_one
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_d0.hex_eb.Thm_PI_PolynomialProperness_TauN_T_ne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcN.F2
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.B3
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open PositivityTheory.Rg.BcB.F.B3.PWordId2
variable {hR : Rd.ReadLimit} {π : Submodule ℂ (UA E n → ℂ)} {S T : Finset (Pl E)} {F₀ : Frame0 hR π S} (F : RunFrame F₀ T)
namespace PositivityTheory.Rg.BcB.F.B3.PWordId2
theorem _root_.solution (hE : GlobalTheory.BCT.Unr E) (h' : LocMatch) (ws : List (List (F.Γ × Bool))) (hws : ws ≠ []) :
    (∀ w ∈ F.d.B, IsHecke (F.d.KU w) (F.d.gU F.m w)) ∧
    (∃ w ∈ F₀.Sec, ∀ y, U.fam F.d.B F.d.KU (F.d.gU F.m) ws.length (lU F ws) w y ≠ 0 → y.1.val.charpoly.Separable) ∧
    ∀ a ≤ n, (IsTestP ((prodL F.d (ls F ws) a).tr F.d.P F.d.one) ∧ IsTestP (prodL F.d (ls F ws) a).t ∧
      IsTestP (seen ((prodL F.d (ls F ws) a).tr F.d.P F.d.one) (prodL F.d (ls F ws) a).t) ∧
      ∀ w ∈ F₀.Sec, Match n a (n - a) w (F.d.μ w) (U.fam F.d.B F.d.KU (F.d.gU F.m) ws.length (lU F ws) w)
        (seen ((prodL F.d (ls F ws) a).tr F.d.P F.d.one) (prodL F.d (ls F ws) a).t w)) ∧
      ∃ w ∈ F₀.Sec, ¬ IsSplitAt w ∧ RegAt2 a (n - a) w ((prodL F.d (ls F ws) a).tr F.d.P F.d.one w) := by
  have hk1 : 1 ≤ ws.length := List.length_pos_iff.2 hws
  exact h' E hE n F.d F.ok F.mok F₀.Sec F₀.hSec F.levOff F.T_ne (wa_mu_unit F) (fun w hw hB hs => wa_good F w hw hB hs)
    (ls F ws) F.m ws.length F.m_pos hk1 (count_ls F ws) (lU F ws) (fun w _ => sph_eq F ws w)
end PositivityTheory.Rg.BcB.F.B3.PWordId2
