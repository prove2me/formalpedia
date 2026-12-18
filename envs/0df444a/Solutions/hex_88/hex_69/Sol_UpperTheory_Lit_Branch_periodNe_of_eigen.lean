-- Prove2me | solution 1 for UpperTheory.Lit.Branch.periodNe_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:52.037943+00:00
-- url     : https://prove2.me/submissions/8851d16d-fc49-4b25-abf7-1ef751c13626

import Definitions.hex_b8.hex_c3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Period
import Definitions.hex_82.hex_de.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchPack
import Definitions.hex_99.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchPeriod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_00.hex_38.Thm_GlobalTheory_PeriodNePf_exists_kf
import Theorems.hex_77.hex_11.Thm_GlobalTheory_T_gridDepth_pays_every_loss
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_e6.hex_07.Thm_UpperTheory_Lit_Branch_packEx_of_eigen
import Theorems.hex_45.hex_c1.Thm_UpperTheory_Lit_Cusp_exists_cusp_form_theta_period_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Branch
namespace UpperTheory.Lit.Branch
theorem _root_.solution : GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CasselmanWallach →
    GlobalTheory.Published.CuspRapidDecay → RealInputE → PeriodNe := by
  intro hHC hCW hCR hR
  have h0 := Cusp.exists_cusp_form_theta_period_ne_zero hHC hCW hCR (packEx_of_eigen hR) GlobalTheory.T.gridDepth_pays_every_loss
  intro ε CF hCF
  obtain ⟨x, hx⟩ := h0 ε CF hCF
  refine ⟨x, fun D large₂ e a b T L μ0 hL G W M hM M₀ MP t ht t0 w w0 => ?_⟩
  obtain ⟨y, hy, v, w', hp⟩ := hx D large₂ e a b T L μ0 hL G W M hM M₀ MP t ht t0
  obtain ⟨a', ha', hp'⟩ := GlobalTheory.PeriodNePf.exists_kf W M hM hCR hHC M₀ MP ht hy v w' hp w w0
  exact ⟨y, hy, a', ha', hp'⟩
end UpperTheory.Lit.Branch
