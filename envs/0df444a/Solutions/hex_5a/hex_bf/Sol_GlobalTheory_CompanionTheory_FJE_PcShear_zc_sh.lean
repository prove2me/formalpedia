-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FJE.PcShear.zc_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:47:41.675655+00:00
-- url     : https://prove2.me/submissions/546e4d27-ea92-43d7-98ae-be2a98718132

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
import Definitions.hex_bf.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentAdditiveLaw
import Definitions.hex_dc.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterPropertiesStatement
import Definitions.hex_54.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterCommutatorStatement
import Definitions.hex_f5.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalPointsHeisenbergGroupStatement
import Definitions.hex_0c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftConjHeisenbergStatement
import Definitions.hex_24.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCoefficientEquivarianceStatement
import Definitions.hex_d4.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientHeisenbergExpansion
import Theorems.hex_35.hex_70.Thm_GlobalTheory_CompanionTheory_FJE_PcShear_jc_zero
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_81.hex_a8.Thm_GlobalTheory_RegSch_CentreWeilComm_IsDer_at
import Theorems.hex_e9.hex_b6.Thm_GlobalTheory_T_rational_points_heisenberg_group
import Theorems.hex_b3.hex_05.Thm_GlobalTheory_T_shift_conj_heisenberg
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FJE GlobalTheory.CompanionTheory.FJE.PcShear
namespace GlobalTheory.CompanionTheory.FJE.PcShear
theorem _root_.solution {D : D7} {n ρ p : ℕ} {hn : ρ + p = n} (M : Maps D hn) (m : Meas D ρ p)
    (ψ : AddChar (AF D.host.F) ℂ) (b₀ : HermE D ρ) (F : G D n → ℂ) (hF : LeftInv (GF D n) F)
    (ξ : Matrix (Fin ρ) (Fin p) D.host.E) (k : G D n) :
    zc M m ψ b₀ F (M.sh (GlobalTheory.CompanionTheory.FJE.rt ξ) * k) = zc M m ψ b₀ F k := by
  unfold zc
  congr 1
  funext z
  have hc : M.sh (GlobalTheory.CompanionTheory.FJE.rt ξ) * M.nzx z 0 = M.nzx z 0 * M.sh (GlobalTheory.CompanionTheory.FJE.rt ξ) := by
    have := GlobalTheory.T.shift_conj_heisenberg M (GlobalTheory.CompanionTheory.FJE.rt ξ) z 0
    rwa [jc_zero, add_zero] at this
  have hr : M.sh (GlobalTheory.CompanionTheory.FJE.rt ξ) ∈ GF D n := (GlobalTheory.T.rational_points_heisenberg_group M).1 ξ
  rw [← mul_assoc, ← hc, mul_assoc, hF _ hr]
end GlobalTheory.CompanionTheory.FJE.PcShear
