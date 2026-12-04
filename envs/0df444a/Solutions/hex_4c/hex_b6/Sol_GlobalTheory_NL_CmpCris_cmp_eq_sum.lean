-- Prove2me | solution 1 for GlobalTheory.NL.CmpCris.cmp_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:23:22.281273+00:00
-- url     : https://prove2.me/submissions/b383810d-7b52-4c49-b235-f4ba2d93fae2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSumStatement
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_4e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZeroStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachCrystallineComparison
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmpIsoOfExpansions
import Theorems.hex_19.hex_96.Thm_GlobalTheory_NL_CmpCris_sum_letE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CmpCris
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace GlobalTheory.NL.CmpCris
theorem _root_.solution [NeZero n] (T : LocLat G Qp LL O) (x : ↥(W.N T)) :
    W.cmp T x = ∑ i : ZMod n, W.cmp T ((letE i : LetA O n) • x) := by
  rw [← map_sum, ← Finset.sum_smul, sum_letE, one_smul]
end GlobalTheory.NL.CmpCris
