-- Prove2me | solution 1 for GlobalTheory.ColPeriod.smul_mem_localizationAt_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:14:22.862534+00:00
-- url     : https://prove2.me/submissions/edc1a534-0e1a-4a8b-998a-6e65f7ca7e55

import Mathlib
import Definitions.hex_76.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeFactsAt
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Theorems.hex_12.hex_fc.Thm_GlobalTheory_LatBasisAt_mem_locRing
import Theorems.hex_ea.hex_49.Thm_GlobalTheory_TestLat_WeylLocal_mem_locRing
import Theorems.hex_b6.hex_a0.Thm_GlobalTheory_TestLat_WeylLocal_ne_zero_of_mem
import Theorems.hex_2c.hex_61.Thm_GlobalTheory_TestLat_WeylLocal_smul_mem_locP
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_TopStep_smul_mem_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator (FnModAt FnMod facTop facPen Zmu)
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (StdOver IsFrames)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (jetSum RatIdx)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat InDeg HAt LatWithBasis)
namespace GlobalTheory.ColPeriod
theorem _root_.solution {K : Type} [Field K] [NumberField K] {Z : Type} [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z]
    [IsScalarTower (𝓞 K) K Z] (w : HeightOneSpectrum (𝓞 K)) (M : Submodule (𝓞 K) Z) {a : K} (ha : w.valuation K a ≤ 1) {y : Z}
    (hy : y ∈ localization₂ w.asIdeal M) : a • y ∈ localization₂ w.asIdeal M := by
  obtain ⟨r, t, h⟩ := w.exists_primeCompl_mul_eq_of_integer a ha
  refine GlobalTheory.TestLat.WeylLocal.smul_mem_locP w M ((GlobalTheory.TestLat.WeylLocal.mem_locRing w a).2 ⟨r, t, t.2, ?_⟩) hy
  rw [← h, mul_inv_cancel_right₀ (GlobalTheory.TestLat.WeylLocal.ne_zero_of_mem w t.2)]
end GlobalTheory.ColPeriod
