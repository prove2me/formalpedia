-- Prove2me | solution 1 for GlobalTheory.TamCnt.genLat_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:17:01.841161+00:00
-- url     : https://prove2.me/submissions/aca7c963-0bea-4845-8848-5c2b0d6bdd09

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.TamCnt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
  (R : Type) [CommRing R] [Algebra F R] (S : Set R)
namespace GlobalTheory.TamCnt
theorem _root_.solution {L L' : Set (Fin M → E)} (h : L ⊆ L') : genLat F R S L ≤ genLat F R S L' := by
  refine AddSubgroup.closure_mono ?_
  rintro y ⟨a, ha, x, hx, rfl⟩
  exact ⟨a, ha, x, h hx, rfl⟩
end GlobalTheory.TamCnt
