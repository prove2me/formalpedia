-- Prove2me | solution 1 for GlobalTheory.NL.WDiv.lev_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:22:58.103184+00:00
-- url     : https://prove2.me/submissions/2d8701d6-7430-45d4-be88-9e0df9768bc1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_bd.hex_f3.Thm_GlobalTheory_NL_WDiv_dense
import Theorems.hex_00.hex_2e.Thm_GlobalTheory_NL_WDiv_lev_eq
import Theorems.hex_42.hex_f9.Thm_GlobalTheory_NL_WDiv_ev_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [IsFractionRing O LL]
omit [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace GlobalTheory.NL.WDiv
theorem _root_.solution (i : ZMod n) (μ : O) {j : ℕ} (h : IsPrimitiveRoot (algebraMap O LL μ) (PD.p ^ j))
    (f : PowerSeries LL) (m : ℕ) : ∃ (a : LetA O n) (c : LL), c ≠ 0 ∧
      PowerSeries.X ^ m ∣ c • W.lev i (algebraMap O LL μ) a - f := by
  obtain ⟨w, hw, hev⟩ := ev_X W i μ (pow_pos PD.hp.pos _) h
  obtain ⟨a, c, hc, h⟩ := dense _ _ hw hev m f
  exact ⟨fun _ => a, c, hc, by rwa [lev_eq]⟩
end GlobalTheory.NL.WDiv
