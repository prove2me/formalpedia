-- Prove2me | solution 1 for GlobalTheory.RSUnfoldW.det_blkU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:32:48.711675+00:00
-- url     : https://prove2.me/submissions/0e2247d6-406f-445b-bc9c-b37aec03a4bd

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_bd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSeriesUnfoldMirabolicStatement
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolicStatement
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_f0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStandardAdelicAddCharGlobalAdelicCharStatement
import Definitions.hex_54.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittakerStatement
import Definitions.hex_f6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalBlockAverageLastColumnEqZeroStatement
import Definitions.hex_aa.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralRankinSelbergThetaEqWhittakerUnfolding
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped ENNReal nonZeroDivisors NNReal
noncomputable section
open GlobalTheory GlobalTheory.RSUnfoldW
open GlobalTheory.CuspGeneric GlobalTheory.MirTower GlobalTheory.ThetaPoisson GroundTheory.Global
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.RSUnfoldW
theorem _root_.solution {r m : ℕ} (y : UnipotentBlockColumnIndex a r m → Ad E) : GeneralLinearGroup.det (blkU y : GA E a) = 1 := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, Units.val_one]
  change (1 + posM Subtype.val y : Matrix (Fin a) (Fin a) (Ad E)).det = 1
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [Matrix.add_apply, posM, Matrix.sum_apply, Finset.sum_eq_zero, add_zero, Matrix.one_apply_eq]
    intro t _
    have := t.2
    rw [Matrix.single_apply_of_ne]
    rintro ⟨e1, e2⟩
    have h1 := congrArg Fin.val e1
    have h2 := congrArg Fin.val e2
    omega
  · intro i j hij
    have h3 : (j : ℕ) < i := hij
    rw [Matrix.add_apply, posM, Matrix.sum_apply, Finset.sum_eq_zero, add_zero, Matrix.one_apply_ne (show i ≠ j from fun h => by subst h; omega)]
    intro t _
    have := t.2
    rw [Matrix.single_apply_of_ne]
    rintro ⟨e1, e2⟩
    have h1 := congrArg Fin.val e1
    have h2 := congrArg Fin.val e2
    omega
end GlobalTheory.RSUnfoldW
