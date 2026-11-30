-- Prove2me | solution 1 for P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData__S_X_d43594fd0c02
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:36:00.72467+00:00
-- url     : https://prove2.me/submissions/bb0ebf55-4953-4960-ae12-9b708ab0e009

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Theorems.hex_e7.hex_e7.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData__S_apply_7080aa18b18f
import Theorems.hex_75.hex_ac.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_____cc_4ec2a86900b2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) : ιS W hR PowerSeries.X = W.π₀₁ := by
  rw [ιS_apply]; exact PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero'
    (Formalism.MainNotions.UnusedSlot80.ToolsR.π₀₁_cc hR))
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
