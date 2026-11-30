-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.NG_equality_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:01.902972+00:00
-- url     : https://prove2.me/submissions/632a7797-d42f-4125-8e17-cf8c4c48f4f5

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_c8.hex_9b.Thm_Formalism_MainNotions_BridgeLemma_NG_Hp_one
import Theorems.hex_08.hex_6f.Thm_Formalism_MainNotions_BridgeLemma_amp_sq_eq
import Theorems.hex_15.hex_42.Thm_Formalism_REAL_sumSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel ComplexConjugate
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hOK : M.OK) (hP : P.PrimeTo) (R : Reps P) (h : NGEqStep P R) (d0 : Datum P) :
    P.Hp = 1 ∧ sumSq R d0 (fun t => ¬ BBne (H := H) t) = nn R d0 ∧ sumSq R d0 (fun _ => True) = nn R d0 := by
  refine ⟨NG_Hp_one hOK P hP, ?_, ?_⟩
  · unfold sumSq nn
    refine tsum_congr (fun d => ?_)
    rw [amp_sq_eq hOK hP.1 R d.1 (h d.1).1 (fun t ht => ((h d.1).2 t ht).1) _ (fun t ht => ((h d.1).2 t ht).2)]
  · unfold sumSq nn
    refine tsum_congr (fun d => ?_)
    rw [amp_sq_eq hOK hP.1 R d.1 (h d.1).1 (fun t ht => ((h d.1).2 t ht).1) _ (fun _ _ => trivial)]
end Formalism.MainNotions.BridgeLemma
