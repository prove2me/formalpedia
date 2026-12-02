-- Prove2me | solution 1 for GlobalTheory.T.etaleSpaceCohomology_levelwise_coproduct_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:17.338155+00:00
-- url     : https://prove2.me/submissions/09487e64-0bd2-4ac2-bf62-37cd2e53039a

import Mathlib
import Definitions.hex_06.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyLevelwiseCoproductBijective
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_9e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyLevelwiseCoproductBijectiveStatement
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_EtC_HCElements_main
import Theorems.hex_c0.hex_b9.Thm_GlobalTheory_EtC_HCofan_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (E : Spc) (ι : Type) (Q : ι → Spc) (a : ∀ i, Q i ⟶ E), (∀ k : SimplexCategoryᵒᵖ, Nonempty (IsColimit (Cofan.mk ((free R).obj (E.obj k)) (fun i => (free R).map ((a i).app k))))) → ∀ n : ℤ, Function.Bijective (fun (x : H R E F n) (i : ι) => pull R (a i) F n x) := by
  first | (exact @GlobalTheory.EtC.HCofan.main) | (exact GlobalTheory.EtC.HCofan.main) | (intros; apply GlobalTheory.EtC.HCofan.main  <;> assumption)
end _root_.GlobalTheory.T
