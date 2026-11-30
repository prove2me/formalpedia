-- Prove2me | solution 1 for GlobalTheory.T.log_det_gram_append_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:23:55.261376+00:00
-- url     : https://prove2.me/submissions/5272bd7d-9ec5-4a18-bd7d-c5da320345f5

import Mathlib
import Definitions.hex_5d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDetGramAppendLe
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDetGramAppendLeStatement
import Theorems.hex_cc.hex_e5.Thm_GlobalTheory_log_det_gram_add_le_of_adapted_frame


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
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m m' : ℕ) (h : HermFam K (Fin m → K)) (h' : HermFam K (Fin m' → K)) (q : (Fin m → K) →ₗ[K] (Fin m' → K)) (C : ℝ), 0 < C → ∀ (σ : K →+* ℂ) (s t : ℕ) (a : Fin s → Fin m → K) (b : Fin t → Fin m → K), LinearIndependent K (Fin.append a b) → LinearIndependent K (q ∘ b) → (∀ i, q (a i) = 0) → ((C : ℂ) • h.gram σ (Fin.append a b) - h'.gram σ (q ∘ Fin.append a b)).PosSemidef → Real.log (h.gram σ a).det.re + Real.log (h'.gram σ (q ∘ b)).det.re ≤ Real.log (h.gram σ (Fin.append a b)).det.re + t * Real.log C := by
  first | exact @GlobalTheory.log_det_gram_add_le_of_adapted_frame | exact GlobalTheory.log_det_gram_add_le_of_adapted_frame | (intros; apply GlobalTheory.log_det_gram_add_le_of_adapted_frame <;> assumption)
end _root_.GlobalTheory.T
