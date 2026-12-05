-- Prove2me | solution 1 for GlobalTheory.LoopC.GenericMean.sub_count
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:32.262227+00:00
-- url     : https://prove2.me/submissions/72ad51e1-a9bd-447a-8158-36c9c5d00507

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesBoundedDetLeSum
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_d4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPowLeCardFlagQuotientStatement
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentBookkeepingDivisorSumLeStatement
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberRootDiscFactorLeHHZStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_2f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CntClLeEncardMul
import Theorems.hex_b4.hex_d7.Thm_GlobalTheory_LoopC_DetCard_main
import Theorems.hex_2d.hex_3f.Thm_GlobalTheory_LoopC_SubCount_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GenericMean
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (D : D7) (L : LatW D) (hp : IsPosDef (D.sp.X 0).hT)
    (hk : finrank D.host.E (D.sp.X 0).V = D.R.k) (hL : L.FG) (hI : Formalism.HermitianLatticesTheory.IsIntegralLat (D.sp.X 0).hT L)
    (n : ℕ) (G : ℝ) :
    (Set.encard {P : LatW D | P ≤ L ∧ rkW D P = n ∧ detW D P ≤ G} : ℝ≥0∞) ≤
      ∑ de ∈ Finset.Icc 1 ⌊G⌋₊, (cntPrim (D.sp.X 0).hT L n de : ℝ≥0∞) *
        ENNReal.ofReal ((G / (de : ℝ)) ^ ((D.R.k : ℝ) + lg2f D.R.f + 1)) := by
  rcases le_or_gt 1 G with hG | hG
  · exact SubCount.main D L hp hk hL hI n G hG
  · have : {P : LatW D | P ≤ L ∧ rkW D P = n ∧ detW D P ≤ G} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro P ⟨h1, -, h2⟩
      obtain ⟨a, b, -⟩ := DetCard.main D P (hL.of_le h1) hp fun x hx y hy => hI x (h1 hx) y (h1 hy)
      have c : (1 : ℝ) ≤ detW D P ^ 2 := by rw [← b]; exact_mod_cast a
      have d : 0 ≤ detW D P := Real.sqrt_nonneg _
      nlinarith
    simp [this]
