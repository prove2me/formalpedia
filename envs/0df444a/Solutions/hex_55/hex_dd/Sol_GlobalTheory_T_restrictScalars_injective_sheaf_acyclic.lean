-- Prove2me | solution 1 for GlobalTheory.T.restrictScalars_injective_sheaf_acyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:29:07.650265+00:00
-- url     : https://prove2.me/submissions/0d897f8e-7165-4a7e-9d33-4d95b110b480

import Mathlib
import Definitions.hex_f9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclic
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_50.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclicStatement
import Theorems.hex_93.hex_35.Thm_GlobalTheory_EtC_restr_injective_acyclic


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
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (I : Shv S) [Injective I] (P : PSh) (n : ℤ), 0 < n → Subsingleton (H R (disc.obj P) ((restr φ).obj I) n) := by
  first
  | exact @GlobalTheory.EtC.restr_injective_acyclic
  | exact GlobalTheory.EtC.restr_injective_acyclic
  | (intros; apply GlobalTheory.EtC.restr_injective_acyclic <;> assumption)
end _root_.GlobalTheory.T
