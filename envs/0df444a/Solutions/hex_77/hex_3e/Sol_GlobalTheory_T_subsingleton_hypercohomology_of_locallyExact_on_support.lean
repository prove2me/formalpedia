-- Prove2me | solution 1 for GlobalTheory.T.subsingleton_hypercohomology_of_locallyExact_on_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:30.113565+00:00
-- url     : https://prove2.me/submissions/c92e088b-03ad-4422-8ff6-c47916ebb7b1

import Mathlib
import Definitions.hex_f3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppo
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ae.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppoStatement
import Theorems.hex_31.hex_72.Thm_GlobalTheory_EtC_subsingleton_of_locExact_supp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (E : Spc) (C : Cx R) [C.IsKInjective], (∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → ∀ (n : ℤ) (b : Sec (C.X n) U), Sec.map (C.d n (n + 1)) b = 0 → Loc U fun V g => ∃ a : Sec (C.X (n - 1)) V, Sec.map (C.d (n - 1) n) a = Sec.res g b) → ∀ n, Subsingleton (CohomologyClass ((chains R).obj E) C n) := by
  first | (exact @GlobalTheory.EtC.subsingleton_of_locExact_supp) | (exact GlobalTheory.EtC.subsingleton_of_locExact_supp) | (intros; apply GlobalTheory.EtC.subsingleton_of_locExact_supp  <;> assumption)
end _root_.GlobalTheory.T
