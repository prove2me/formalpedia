-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Asm.theorem_of_local_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:20.805728+00:00
-- url     : https://prove2.me/submissions/fca5d94c-653c-489d-b4ee-3ca4198ac89f

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_38.hex_55.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RhoLiftOf
import Definitions.hex_9b.hex_26.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusSqBoundOfLocal
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
import Definitions.hex_4b.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSeriesDeltaZero
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_eb.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PtTransRec
import Definitions.hex_74.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSZeroSplit
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Definitions.hex_53.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteMax
import Definitions.hex_95.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerClauseOfAdmitted
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_ea.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfGammaLemmas
import Definitions.hex_fb.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftRingOfUniformizerClause
import Definitions.hex_00.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QPowSmulFrobeniusMem
import Definitions.hex_93.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemGA0ConvVanish
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_64.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LetterConditionGlobal
import Definitions.hex_39.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerClauseOfAdmittedAlt
import Definitions.hex_74.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusLiftLemmasOfAdmitted
import Theorems.hex_07.hex_1c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_rhoLift_of_Adm
import Theorems.hex_dc.hex_6f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_h2_bound_of_admitted
import Theorems.hex_ab.hex_4f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_lemmaGs_rec
import Theorems.hex_c5.hex_35.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_frobenius_lift_lemmas_of_admitted
import Theorems.hex_c2.hex_0b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_steps6_of
import Theorems.hex_ad.hex_cb.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DLev_lemmaDN0_L
import Theorems.hex_b2.hex_77.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_bigCellDetWeightedEnergyIntegral_dual_lemma_of_admitted
import Theorems.hex_eb.hex_96.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lattice_bound_three_six_of
import Theorems.hex_57.hex_52.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_stmt_of_lemmas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Asm
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
namespace Formalism.MainNotions.RamifiedCoefficientChains.Asm
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (CR CA CB CK : ℝ)
    (h12 : admitted D HW F Cm CR CA CB CK → cocyclesToWachVectorsBoundAtGoodExtensions D HW F)
    (h23 : Formalism.MainNotions.LiftingTheory.adm23 D HW F) (hC4 : Formalism.MainNotions.N.LetterConditionGlobal D HW F) :
    Stmt D HW F Cm 25 CR CA CB CK :=
  stmt_of_lemmas D HW F Cm CR CA CB CK fun hA =>
    have hG : ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
        [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], LemmaGs ((HW l).W K 1 LL hg) :=
      fun l _ K LL hg _ => lemmaGs_rec D HW F Cm hA h23 hC4 l K LL hg
    have hDN : ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
        [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], LemmaDN ((HW l).W K 1 LL hg) :=
      fun l _ K LL hg _ => Formalism.MainNotions.RamifiedCoefficientChains.S9.bigCellDetWeightedEnergyIntegral.dual_lemma_of_admitted D HW F Cm hA l K LL hg
    have hDN0 := Formalism.MainNotions.RamifiedCoefficientChains.S9.DLev.lemmaDN0_L D HW F Cm hA.1 hA.2.2.2.2.2.2.2.2.2.2.1
    ⟨h12 hA,
      fun l _ K LL hg _ => lattice_bound_three_six_of _
        (frobenius_lift_lemmas_of_admitted D HW F Cm hA (fun l _ K LL hg _ => h2_bound_of_admitted D HW F Cm hA l K LL hg) hDN hDN0 hG
          l K LL hg)
        (Formalism.MainNotions.N.Pv.LocalLengthBound.steps6_of D HW F Cm CR CA CB CK hA hG hDN hDN0 l K LL hg),
      rhoLift_of_Adm D HW F Cm hA⟩
end Formalism.MainNotions.RamifiedCoefficientChains.Asm
