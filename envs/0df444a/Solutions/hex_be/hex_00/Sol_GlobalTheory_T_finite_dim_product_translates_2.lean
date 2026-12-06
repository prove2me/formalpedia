-- Prove2me | solution 2 for GlobalTheory.T.finite_dim_product_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:54:54.901171+00:00
-- url     : https://prove2.me/submissions/cdee0078-3be7-40b6-b36d-95ccf0d7bf6f

import Mathlib
import Definitions.hex_7d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimProductTranslates
import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimProductTranslatesStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_44.hex_ba.Thm_GlobalTheory_TorFin_Comb_finiteDimensional_span_translates_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G ι : Type) [Group G] (T : ι → Set G) (c : G → ℂ), (∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) → (∀ i, FiniteDimensional ℂ (Submodule.span ℂ {f : G → ℂ | ∃ a ∈ T i, f = fun g => c (a * g)})) → ∀ l : List ι, l.Nodup → FiniteDimensional ℂ (Submodule.span ℂ {f : G → ℂ | ∃ a : ι → G, (∀ i, a i ∈ T i) ∧ f = fun g => c ((l.map a).prod * g)}) := by
  first | exact @GlobalTheory.TorFin.Comb.finiteDimensional_span_translates_prod | exact GlobalTheory.TorFin.Comb.finiteDimensional_span_translates_prod | (intros; apply GlobalTheory.TorFin.Comb.finiteDimensional_span_translates_prod <;> assumption)
end _root_.GlobalTheory.T
