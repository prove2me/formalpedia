-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_le_sup_prod_smul_4b3106029804
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:00:23.360168+00:00
-- url     : https://prove2.me/submissions/e9ae1e04-cc8c-442e-bdd4-b8f1886436a9

import Mathlib
import Definitions.hex_70.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepThreeAway
import Definitions.hex_fe.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepThreeOnW
import Definitions.hex_4c.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThree
import Theorems.hex_7f.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_le_sup_mul_smul_ebaf2318f821

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution {ι : Type*} {G F : Submodule A M} (s : Finset ι) (P : ι → Ideal A)
    (h : ∀ i ∈ s, F ≤ G ⊔ P i • F) : F ≤ G ⊔ (∏ i ∈ s, P i) • F := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top, Submodule.top_smul]; exact le_sup_right
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact le_sup_mul_smul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end GroundTheory.Heights₂.Heights.Kleiman
