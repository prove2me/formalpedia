-- Prove2me | solution 1 for P2M_GlobalTheory_FlipTranslates_symplO_add_right__b9d94ff8b03e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:57:46.742927+00:00
-- url     : https://prove2.me/submissions/016315c8-f0bb-4a0e-97ba-d8b3f492681c

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralFlipMapsHalfTranslatesSpan
import Theorems.hex_f4.hex_4b.Thm_GlobalTheory_FinTranslate_symplOH_add_right
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right
import Theorems.hex_90.hex_cc.Thm_GlobalTheory_SplitScalar_symplOH_add_right
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_WeilVacMove_symplOH_add_right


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
theorem _root_.solution (V W : HSp D) (x y y' : WO V W) :
    symplO V W x (y + y') = symplO V W x y + symplO V W x y' := by
  rw [← symplOH_add_self V W x (y + y'), ← symplOH_add_self V W x y, ← symplOH_add_self V W x y',
    symplOH_add_right]
  abel
end GlobalTheory.FlipTranslates
