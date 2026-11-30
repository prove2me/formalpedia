-- Prove2me | solution 1 for GlobalTheory.RowsFive.rows_three_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:54:12.987998+00:00
-- url     : https://prove2.me/submissions/30a6b8a3-6572-4b2c-92de-3e881464e664

import Mathlib
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdmissibleFamilySatisfiesRowEstimates
import Theorems.hex_0a.hex_85.Thm_GlobalTheory_RowsFive_rowsND_of
import Theorems.hex_2b.hex_c1.Thm_GlobalTheory_RowsFive_rowsDeg_of
import Theorems.hex_78.hex_87.Thm_GlobalTheory_RowsFive_rowsOne_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma Formalism.MainNotions.BridgeLemma₂ Formalism.L2.SG.RowsU
set_option linter.unusedVariables false
open GlobalTheory GlobalTheory.RowsFive
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowsFive
theorem _root_.solution : ∀ (eps : ℝ) (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1) (Cg cb Cu cT CT C0 A : ℝ), VanishingOnXAndXPlus.FamilyRowsExist Fm → VanishingOnXAndXPlus.admF6 Fm Cg cb Cu cT CT C0 → VanishingOnXAndXPlus.admF7 Fm Cg cb Cu cT CT C0 → VanishingOnXAndXPlus.admF8 Fm Cg cb Cu cT CT C0 A → VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0 → rows_TiesF Fm C1 X Y → (∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairTermInjective (X x hx i) (Y x hx i u u')) → (∀ x (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairBetaLattice (Fm.D x i) u u') → ∀ U : UC, UAdm Fm C1 X Y Cg cb Cu cT CT C0 A U → ∀ C ≥ c0U CT A C0 Fm.CGam U, OwnEv Fm fun C' Cl x i => ∀ (hx : Fm.x1 < x) u u', Cnt.Hyp (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A → RowsND (X x hx i) (Y x hx i u u') C ∧ RowsDeg (X x hx i) (Y x hx i u u') C ∧ RowsOne (X x hx i) (Y x hx i u u') C := by
  intro eps Fm C1 X Y Cg cb Cu cT CT C0 A h10a h6 h7 h8 h10b hT hTI hBL U hU C hC
  have g1 := rowsND_of Fm C1 X Y Cg cb Cu cT CT C0 A h10a h6 h7 h8 h10b hT U hU C ((le_max_left _ _).trans hC)
  have g2 := rowsDeg_of Fm C1 X Y Cg cb Cu cT CT C0 A h10a h6 h7 h8 h10b hT U hU C
    (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
  have g3 := rowsOne_of Fm C1 X Y Cg cb Cu cT CT C0 A h10a h6 h7 h8 h10b hT hTI hBL U hU C
    (((le_max_right _ _).trans (le_max_right _ _)).trans hC)
  exact (g1.and (g2.and g3)).mono fun C' Cl x i h hx u u' hH => ⟨h.1 hx u u' hH, h.2.1 hx u u' hH, h.2.2 hx u u' hH⟩
end GlobalTheory.RowsFive
