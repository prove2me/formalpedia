-- Prove2me | solution 1 for GlobalTheory.T.relIndex_append_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:07:03.392154+00:00
-- url     : https://prove2.me/submissions/a4141bde-4aa5-4318-a597-fabf9ec6038f

import Mathlib
import Definitions.hex_55.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexAppendLeMul
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_7e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexAppendLeMulStatement
import Theorems.hex_05.hex_59.Thm_GlobalTheory_AdaptedFrameIndex_relIndex_span_append_le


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
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m m' : ℕ) (q : (Fin m → K) →ₗ[K] (Fin m' → K)) (W : Submodule (𝓞 K) (Fin m → K)), W.FG → ∀ (s t : ℕ) (a : Fin s → Fin m → K) (b : Fin t → Fin m → K), IsFrame K (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)) a → IsFrame K W (Fin.append a b) → (Submodule.span (𝓞 K) (Set.range (Fin.append a b))).toAddSubgroup.relIndex W.toAddSubgroup ≤ (Submodule.span (𝓞 K) (Set.range a)).toAddSubgroup.relIndex (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)).toAddSubgroup * (Submodule.span (𝓞 K) (Set.range (q ∘ b))).toAddSubgroup.relIndex (W.map (q.restrictScalars (𝓞 K))).toAddSubgroup := by
  first | exact @GlobalTheory.AdaptedFrameIndex.relIndex_span_append_le | exact GlobalTheory.AdaptedFrameIndex.relIndex_span_append_le | (intros; apply GlobalTheory.AdaptedFrameIndex.relIndex_span_append_le <;> assumption)
end _root_.GlobalTheory.T
