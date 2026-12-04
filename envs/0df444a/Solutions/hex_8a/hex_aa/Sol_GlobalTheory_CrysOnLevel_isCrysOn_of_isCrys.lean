-- Prove2me | solution 1 for GlobalTheory.CrysOnLevel.isCrysOn_of_isCrys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:35.6598+00:00
-- url     : https://prove2.me/submissions/f36d305f-449b-4ea5-b110-1fca4f9bc210

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTheoremModule
import Definitions.hex_83.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExtStatement
import Definitions.hex_ee.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOnOfIsCrys
import Theorems.hex_a3.hex_2a.Thm_GlobalTheory_T_restrict_crystalline_deRham_finiteExt
import Theorems.hex_1a.hex_06.Thm_GlobalTheory_TorsionBoundCompare_crys_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.CrysOnLevel
namespace GlobalTheory.CrysOnLevel
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (Y : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)), IsCrys ((D.loc l).PD K) Y.ρ → Formalism.MainNotions.LocalSituation.IsCrysOn (Formalism.MainNotions.LocalSituation.sit D.loc HW l (D.locA l) K s LL h) ((HW l).W K s LL h).GKs Y := by
  intro D HW l _ K s LL h Y hY
  exact (GlobalTheory.TorsionBoundCompare.crys_iff D.loc HW (D.locA l) h Y).mpr
    ((GlobalTheory.T.restrict_crystalline_deRham_finiteExt l (D.loc l) (D.locA l) (D.locT l) K (GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified.levelField K s) LL h.2.2.1
      Y.V Y.ρ).1 hY)
end GlobalTheory.CrysOnLevel
