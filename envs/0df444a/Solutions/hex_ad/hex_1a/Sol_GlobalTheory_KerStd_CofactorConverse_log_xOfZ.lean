-- Prove2me | solution 1 for GlobalTheory.KerStd.CofactorConverse.log_xOfZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:14:11.300718+00:00
-- url     : https://prove2.me/submissions/9abf3275-e363-43f5-aef3-a3d91e0adc91

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Theorems.hex_fb.hex_55.Thm_GlobalTheory_KerStd_CofactorConverse_xOfZ_eq
import Theorems.hex_fc.hex_43.Thm_GlobalTheory_KerStd_CofactorConverse_cc_linP
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add
import Theorems.hex_26.hex_80.Thm_Formalism_L2_Th1_D_Pair_ps_comp
import Theorems.hex_92.hex_df.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual2
import Theorems.hex_2f.hex_7a.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_subst_comb
import Theorems.hex_87.hex_55.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_zXY_eq
import Theorems.hex_38.hex_6f.Thm_Formalism_L2_Th1_D_expSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.KerStd.CofactorConverse
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog ZV)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK IsLawOfLog mvExp_add)
open Formalism.L2.Th1.D
open Formalism.L2.Th1.D.Pair
open Formalism.L2.Th1.D.TranslateJetMomentLawAnyIdempotentLevel (pXY zXY_eq dual2 subst_comb)
open MvPowerSeries
variable {K0 K : Type} [Field K0] [Field K] {ι : Type} {d N0 N1 : ℕ} [NeZero d]
namespace GlobalTheory.KerStd.CofactorConverse
theorem _root_.solution {l : ℕ} (hl : 2 ≤ l) (j : K0 →+* K) (σ : K0 →+* K0) (om oms : ι → K0) (a : Fin N0)
    (b : Fin N1) (x : Bool × ι) :
    PowerSeries.subst (xOfZ (d := d) l j σ om oms (x.1, x.2, a, b)) (lgF K l) =
      linP (d := d) j σ om oms a b x := by
  rw [xOfZ_eq l j σ om oms a b x, ps_comp (cc_linP j σ om oms a b x) (expSpec K l hl).1,
    (expSpec K l hl).2.1,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (cc_linP j σ om oms a b x))]
end GlobalTheory.KerStd.CofactorConverse
