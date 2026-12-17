-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LPartFT.clause1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:18:02.679634+00:00
-- url     : https://prove2.me/submissions/618047b5-e1a8-497b-85f8-387b7c5cd116

import Definitions.hex_0b.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTE
import Definitions.hex_22.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFT
import Theorems.hex_d6.hex_d8.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_j_zero
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_CovolumeOneSelfDual_unfold
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_e2.hex_fa.Thm_P2M_PositivityTheory_Rg_Rsw_L_LPartFT_compl_c__910ee39f6d53
import Theorems.hex_29.hex_76.Thm_P2M_PositivityTheory_Rg_Rsw_L_LPartFT_mul_c__7c8ee9218177
import Theorems.hex_57.hex_ca.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_mA_one
import Theorems.hex_16.hex_ea.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_mat_w
import Theorems.hex_81.hex_c0.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_mem_gf_of
import Theorems.hex_54.hex_93.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_partial_fourier_second_term
import Theorems.hex_f1.hex_99.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_repMat_zero
import Theorems.hex_3e.hex_5e.Thm_PositivityTheory_Rg_Rsw_L_LPartFT_wr_unit
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPartFT
variable {D : D7} {n r t : ℕ}
namespace PositivityTheory.Rg.Rsw.L.LPartFT
theorem _root_.solution {V : HSp D} {ψ χ θ μ ω} (hS : SetW D n V ψ χ θ μ ω) (hn : r + t = n) (M : Maps D hn)
    (μr : Measure (Mx D V.rank r)) (hμr : ∃ 𝓕, IsCovolOne (ratMx D V.rank r) μr 𝓕) (Φ : schwartzA θ V.rank n) :
    (ω M.w Φ).1 0 = ∫ x, Φ.1 (jn hn x 0) ∂μr := by
  have hmat : mat M.w = (repMat (D.sp.cm.sig : D.host.E →+* D.host.E) (h0 D r).1 1).map (incA D) := by
    rw [h0, repMat_zero, mA_one, Matrix.mul_one, mat_w]
  have hγ : M.w ∈ GF D n := mem_gf_of _ (wr_unit (D.sp.cm.sig : D.host.E →+* D.host.E) hn).1 (wr_unit (D.sp.cm.sig : D.host.E →+* D.host.E) hn).2 (mat_w hn M)
  rw [partial_fourier_second_term hS Φ r (by omega) μr hμr (c₁ D hn) 1 (compl_c₁ hn) (h0 D r) M.w hγ hmat]
  unfold J pull
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [j_zero, mul_one]
  exact congrArg Φ.1 (mul_c₁ hn y)
end PositivityTheory.Rg.Rsw.L.LPartFT
