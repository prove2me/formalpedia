-- Prove2me | solution 1 for GlobalTheory.T.exists_section_of_etale_surjective_of_SH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:41:00.605143+00:00
-- url     : https://prove2.me/submissions/37b6701f-6496-4c90-8d96-c3cdf0aa7a93

import Mathlib
import Definitions.hex_dd.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSurjectiveSectionOfSH
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_a7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSurjectiveSectionOfSHStatement
import Theorems.hex_13.hex_b5.Thm_GlobalTheory_EtC_etale_surjective_section_of_SH
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99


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
theorem _root_.solution : ∀ (A : Type) [CommRing A], SH A → ∀ (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of A)), Etale f → Surjective f → ∃ s : Spec (CommRingCat.of A) ⟶ Y, s ≫ f = 𝟙 _ := by
  first | exact @GlobalTheory.EtC.etale_surjective_section_of_SH | exact GlobalTheory.EtC.etale_surjective_section_of_SH | (intros; apply GlobalTheory.EtC.etale_surjective_section_of_SH <;> assumption)
end _root_.GlobalTheory.T
