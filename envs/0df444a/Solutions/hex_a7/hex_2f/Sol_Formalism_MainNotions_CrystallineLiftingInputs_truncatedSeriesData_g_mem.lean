-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.g_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:39.081619+00:00
-- url     : https://prove2.me/submissions/85a19507-850a-4f82-9ccc-73ac8e1c9e2e

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_8f.hex_6d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_rem_mem
import Theorems.hex_79.hex_e8.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_f_mem
import Theorems.hex_ae.hex_86.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_f_unit
import Theorems.hex_88.hex_b3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_div__d3d4d31065ba
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392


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
theorem _root_.solution (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W) {j M X y : ℕ} {r : LetA O n}
    (h : Formalism.MainNotions.CrystallineLiftingInputs.IsRem W j M X y r) : ∃ g ∈ W.AΔ,
      ((W.φA ^ j) W.π₀) ^ y - r = Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X * g := by
  obtain ⟨g, hg⟩ := h.2
  refine ⟨g, Formalism.MainNotions.LiftingTheory.lifta_divΔ W _ g (f_mem W hR.πΔ M X) (f_unit W hR M X) ?_, hg⟩
  rw [← hg]
  exact W.AΔ.sub_mem (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ W hR.πΔ j) _) (rem_mem W hR.πΔ h)
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
