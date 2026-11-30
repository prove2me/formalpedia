-- Prove2me | solution 1 for GlobalTheory.Jet.thetaA_casK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:57:00.719815+00:00
-- url     : https://prove2.me/submissions/6dd4341f-cfe5-4929-8792-beb742516d38

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_d7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlices
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KHighestEqSmulOfMinusKilled
import Theorems.hex_62.hex_52.Thm_Formalism_REAL_arrModule
import Theorems.hex_d5.hex_06.Thm_Formalism_REAL_compactCasimir_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet
namespace GlobalTheory.Jet
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n j : ℕ} (ε : Fin n → Bool)
    (E : Fin n → Fin n → Module.End ℂ V) (hE : GlRel E) (F : Arr V n j) :
    thetaA E j (CasK ε (arrE E j) F) = CasK ε E (thetaA E j F) := by
  have harr : ∀ (c d : Fin n) (H : Arr V n j), thetaA E j (arrE E j c d H) = E c d (thetaA E j H) :=
    ((arrModule V n ε E j).1 hE).2
  rw [compactCasimir_apply, compactCasimir_apply, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs with h
  · rw [harr, harr]
  · exact map_zero _
end GlobalTheory.Jet
