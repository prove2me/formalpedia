-- Prove2me | solution 1 for GlobalTheory.MomT.suppBar_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:33:27.534392+00:00
-- url     : https://prove2.me/submissions/a9d01410-c209-4661-9c21-bed3ceb5766f

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ce.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFacts
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotDivLatMulLatHomAt
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepsSupOfFiniteQuot
import Definitions.hex_f3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFacts
import Definitions.hex_33.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSplitPlace
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Definitions.hex_74.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegOneZpowRound
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentCompanion
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexPerDvd
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ApplyMemLocP
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Definitions.hex_b6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemSuppBarOfNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.MomT
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.MomT
theorem _root_.solution {d : Deco E a ST SG} {d' : Deco E b ST SG'} (hd' : d'.Ok) {x y : HomE E a b} (hx : x ∈ suppBar d d')
    (hy : ∀ P : ST, ∀ v ∈ d.at P.1, y v ∈ d'.at P.1 ∧ d'.f P (y v) = 0) : x + y ∈ suppBar d d' := by
  intro P v hv
  refine ⟨add_mem (hx P v hv).1 (hy P v hv).1, ?_⟩
  rw [LinearMap.add_apply, hd'.f_add P _ (hx P v hv).1 _ (hy P v hv).1, (hy P v hv).2, add_zero, (hx P v hv).2]
end GlobalTheory.MomT
