-- Prove2me | solution 1 for GlobalTheory.PlaceAbove.places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:53.429503+00:00
-- url     : https://prove2.me/submissions/b7c83956-f85a-4693-ae74-a3fcffa260a0

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Theorems.hex_d2.hex_77.Thm_P2M_GlobalTheory_PlaceAbove_exists_under_eq__3c866df85f76
import Theorems.hex_5f.hex_d4.Thm_GlobalTheory_PlaceAbove_exists_absE_locIdele_ne_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.PlaceAbove
namespace GlobalTheory.PlaceAbove
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
    (∀ v : HeightOneSpectrum (𝓞 F), ∃ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v) ∧
      ∀ w : HeightOneSpectrum (𝓞 E), ∃ x : (w.adicCompletion E)ˣ, absE F E (locIdele F w x) ≠ 1 :=
  fun _ _ _ _ _ _ _ => ⟨exists_under_eq', exists_absE_locIdele_ne_one⟩
end GlobalTheory.PlaceAbove
