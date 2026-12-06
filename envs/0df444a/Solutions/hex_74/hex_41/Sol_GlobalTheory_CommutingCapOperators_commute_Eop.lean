-- Prove2me | solution 1 for GlobalTheory.CommutingCapOperators.commute_Eop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:48:19.497162+00:00
-- url     : https://prove2.me/submissions/2be88b68-d657-4977-9f1c-1b29b349ad7e

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_ff.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteCap
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CommutingCapOperators
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CommutingCapOperators
theorem _root_.solution {T : Module.End ℂ (Sm E a)} (h : ∀ X : Lie E a, Commute T (lie E a X))
    (τ : E →+* ℂ) (i j : Fin a) : Commute T (Eop τ i j) := by
  have h1 : ∀ c : Cinf E, Commute T (lieS E a i j c) := fun c => h _
  unfold Eop
  exact ((h1 _).sub_right ((h1 _).smul_right _)).smul_right _
end GlobalTheory.CommutingCapOperators
