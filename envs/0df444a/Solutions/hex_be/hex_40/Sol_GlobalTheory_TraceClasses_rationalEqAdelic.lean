-- Prove2me | solution 1 for GlobalTheory.TraceClasses.rationalEqAdelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:57.405371+00:00
-- url     : https://prove2.me/submissions/f9016c06-e251-4b27-be43-a7bbcf1ec348

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_8b.hex_1f.Thm_GlobalTheory_TraceClasses_invol_theta
import Theorems.hex_3f.hex_d6.Thm_GlobalTheory_TraceClasses_mapsTo
import Theorems.hex_c4.hex_b6.Thm_GlobalTheory_TraceClasses_diagonal_injective
import Theorems.hex_d0.hex_42.Thm_GlobalTheory_TraceClasses_surjOn
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_66.Thm_GlobalTheory_Published_exists_cc_eq_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
namespace GlobalTheory.TraceClasses
theorem _root_.solution : RationalEqAdelic := by
  intro E _ _ _ _ r G hG hG0 P
  obtain ⟨θ, h0, hθ⟩ := GlobalTheory.Published.exists_cc_eq_neg E
  let d : plus P := ⟨algebraMap E _ θ * algebraMap E _ θ, by
    change invol P _ = _
    rw [map_mul, invol_theta P hθ, neg_mul_neg]
    rfl⟩
  exact ⟨mapsTo P G, (diagonal_injective P h0 hθ (d := d) rfl).injOn, surjOn P h0 hθ (d := d) rfl hG hG0⟩
end GlobalTheory.TraceClasses
