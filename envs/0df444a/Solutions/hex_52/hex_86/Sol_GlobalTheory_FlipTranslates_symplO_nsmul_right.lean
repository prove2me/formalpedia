-- Prove2me | solution 1 for GlobalTheory.FlipTranslates.symplO_nsmul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:09:26.949484+00:00
-- url     : https://prove2.me/submissions/81d3107c-d1cc-4de4-ab2f-2e276a12f8a8

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralFlipMapsHalfTranslatesSpan
import Theorems.hex_68.hex_4c.Thm_P2M_GlobalTheory_FlipTranslates_symplO_add_right__b9d94ff8b03e
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_PlaceModel_symplO_zero_right
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.FlipTranslates
open GlobalTheory.SplitScalar
variable {D : D7}
namespace GlobalTheory.FlipTranslates
theorem _root_.solution (V W : HSp D) (x y : WO V W) (k : ℕ) :
    symplO V W x (k • y) = k • symplO V W x y := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul, symplO_zero_right]
  | succ k ih => rw [succ_nsmul, symplO_add_right', ih, succ_nsmul]
end GlobalTheory.FlipTranslates
