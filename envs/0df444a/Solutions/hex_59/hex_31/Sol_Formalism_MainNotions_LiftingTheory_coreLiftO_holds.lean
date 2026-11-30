-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.coreLiftO_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:34:45.814469+00:00
-- url     : https://prove2.me/submissions/393d5ad2-762e-4712-97b6-604f6e376b1f

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_9a.hex_4a.Thm_Formalism_MainNotions_LiftingTheory_arith_sizeA
import Theorems.hex_f6.hex_db.Thm_Formalism_MainNotions_LiftingTheory_arith_sizeB
import Theorems.hex_c0.hex_69.Thm_Formalism_MainNotions_LiftingTheory_arith_Mmax_le_left
import Theorems.hex_c2.hex_a6.Thm_Formalism_MainNotions_LiftingTheory_arith_Mmax_le_right
import Theorems.hex_f8.hex_5a.Thm_Formalism_MainNotions_LiftingTheory_arith_jumpSet_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) : coreLiftO W 23 32 32 := by
  intro T₁ Mi hi _ _
  have : Fact PD.p.Prime := ⟨PD.hp⟩
  have hM := arith_Mmax_le_left n Mi hi
  have hh := arith_Mmax_le_right n Mi hi
  have hj := arith_jumpSet_mem W T₁ (Mmax n Mi) (Mmax n hi)
  have hB := arith_sizeB PD.p W.s (Mmax n Mi) (Mmax n hi) (Hmax n Mi hi) _ W.s_pos hM hh hj
  have hB' : (ePB PD.p W.s (Mmax n Mi) (Hmax n Mi hi) (jumpSet W T₁ (Mmax n Mi) (Mmax n hi)) : ℝ) ≤
      32 * (Hmax n Mi hi : ℝ) * W.s := by exact_mod_cast hB
  refine ⟨fun hA => ?_, fun _ => ?_, fun _ hs => ?_⟩
  · exact arith_sizeA PD.p hA.2.2 _ _ _ _ hM hh hj
  · linarith
  · have h1 : ((W.s : ℕ) : ℝ) = 1 := by rw [hs]; norm_num
    rw [h1, mul_one] at hB'
    exact hB'
end Formalism.MainNotions.LiftingTheory
