-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.partialSum_gamma_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:57:02.10425+00:00
-- url     : https://prove2.me/submissions/1a54aa93-3abd-493e-a549-b4c1a3510f5f

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerSmulOfLevelOne
import Theorems.hex_3e.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_P0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution (T : LocLat G Qp LL O) (K : ℕ) (c : ℕ → W.DD T) :
    W.γ T (P0 W T K c) - P0 W T K c = ∑ y ∈ Finset.range K,
      ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K - Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y) •
        (W.γ T (W.π₀ ^ y • c y) - W.π₀ ^ y • c y) := by
  rw [P0, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(W.γ T).map_smul, smul_sub]
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
