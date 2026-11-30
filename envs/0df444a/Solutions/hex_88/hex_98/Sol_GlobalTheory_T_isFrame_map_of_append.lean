-- Prove2me | solution 1 for GlobalTheory.T.isFrame_map_of_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:15:18.916779+00:00
-- url     : https://prove2.me/submissions/b0198920-041a-4666-a766-11c7a22e226d

import Mathlib
import Definitions.hex_d2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrameMapOfAppend
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrameMapOfAppendStatement
import Theorems.hex_05.hex_e6.Thm_GlobalTheory_isFrame_map_of_append_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m m' : ℕ) (q : (Fin m → K) →ₗ[K] (Fin m' → K)) (W : Submodule (𝓞 K) (Fin m → K)) (s t : ℕ) (a : Fin s → Fin m → K) (b : Fin t → Fin m → K), IsFrame K (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)) a → IsFrame K W (Fin.append a b) → IsFrame K (W.map (q.restrictScalars (𝓞 K))) (q ∘ b) := by
  first | exact @GlobalTheory.isFrame_map_of_append_frame | exact GlobalTheory.isFrame_map_of_append_frame | (intros; apply GlobalTheory.isFrame_map_of_append_frame <;> assumption)
end _root_.GlobalTheory.T
