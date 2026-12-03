-- Prove2me | solution 1 for GlobalTheory.EtC.LaurentFinite.subsingleton_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:31:45.268888+00:00
-- url     : https://prove2.me/submissions/5720432c-5b18-4b15-aa4b-9b9d9748ca50

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
import Theorems.hex_41.hex_05.Thm_GlobalTheory_EtC_LaurentFinite_spMap_comp_eq_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentFinite
namespace GlobalTheory.EtC.LaurentFinite
theorem _root_.solution (q : ℕ) (n i : ℤ) {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (g : B →+* A) (h : g.comp f = RingHom.id A)
    (hB : Subsingleton (Ht q (sp B) n i)) : Subsingleton (Ht q (sp A) n i) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : Ht q (sp A) n i, pull _ (spMap g) _ _ (pull _ (spMap f) _ _ z) = z := by
    intro z
    rw [← pull_comp, spMap_comp_eq_id f g h, pull_id]
  rw [← key x, ← key y, Subsingleton.elim (pull _ (spMap f) _ _ x) (pull _ (spMap f) _ _ y)]
end GlobalTheory.EtC.LaurentFinite
