-- Prove2me | solution 1 for GlobalTheory.SingleDatum.AddValue.theta_transSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:04.451991+00:00
-- url     : https://prove2.me/submissions/9a0f4803-1acb-4ff2-a213-f7860368b3c0

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_40.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaKernelTranslateSumEqClassicalShortSeriesStatement
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignThird
import Definitions.hex_09.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaValueComplexPointEqClassicalTheta
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_dc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AdmissibleColumnsLeAndHarmonicMapCover
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTermsMeanZeroUnipotentRadical
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_9c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordEqOfPerConj
import Definitions.hex_a6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAntilinear
import Definitions.hex_17.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqRootIdentity
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ec.hex_07.Thm_GlobalTheory_AdTh_MovedSum_finite_levQ
import Theorems.hex_cb.hex_a8.Thm_GlobalTheory_AdTh_ShortSeries_finite_levQ
import Theorems.hex_f1.hex_82.Thm_GlobalTheory_AnisoMean_isTheta_heisO
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_2a.hex_6e.Thm_GlobalTheory_TwistFactorCompare_isTheta_heisO
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_WeilVacMove_isTheta_add
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul
import Theorems.hex_0e.hex_3b.Thm_GlobalTheory_WeilVacMove_isTheta_zero
import Theorems.hex_75.hex_35.Thm_GlobalTheory_finite_levQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.SingleDatum GlobalTheory.SingleDatum.AddValue
namespace GlobalTheory.SingleDatum.AddValue
theorem _root_.solution {D : D7} {H : Geo.Tor.Host D.host.E} {Dw : Datum H} {ψ : AddChar (AF D.host.F) ℂ}
    (hψ : IsStdChar D ψ (-1)) (V W : HSp D) (l : Geo.Tor.Level H) (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin W.rank → D.host.E))
    (e : AE D) {f₀ : WO V W → ℂ} (hf : IsThetaFunO ψ V W f₀) (w : (Fin V.rank → LevQ Dw l) → ℂ) :
    IsThetaFunO ψ V W (transSum ψ V W l ι e f₀ w) := by
  haveI := GlobalTheory.AdTh.ShortSeries.finite_levQ Dw l
  letI : Fintype (Fin V.rank → LevQ Dw l) := Fintype.ofFinite _
  unfold transSum
  rw [finsum_eq_sum_of_fintype]
  refine GlobalTheory.WeilVacMove.isTheta_smul _ ?_
  exact Finset.sum_induction _ (IsThetaFunO ψ V W) (fun _ _ => GlobalTheory.WeilVacMove.isTheta_add) GlobalTheory.WeilVacMove.isTheta_zero
    fun q _ => GlobalTheory.WeilVacMove.isTheta_smul _ (GlobalTheory.AnisoMean.isTheta_heisO hψ hf _)
end GlobalTheory.SingleDatum.AddValue
