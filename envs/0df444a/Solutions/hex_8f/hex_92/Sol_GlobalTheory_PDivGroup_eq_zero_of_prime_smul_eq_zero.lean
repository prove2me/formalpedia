-- Prove2me | solution 1 for GlobalTheory.PDivGroup.eq_zero_of_prime_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:55:04.872319+00:00
-- url     : https://prove2.me/submissions/bb911647-38fc-45a4-9ada-51c2f2a7b313

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_58.hex_4c.Thm_GlobalTheory_PDivGroup_prime_smul_id_app
import Theorems.hex_82.hex_dc.Thm_GlobalTheory_PDivGroup_Test_mulP_injective
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.PDivGroup
theorem _root_.solution {G H : PDivGroup p R} {f : G ⟶ H}
    (e : (p : ℤ_[p]) • f = 0) : f = 0 := by
  have e' : ((p : ℤ_[p]) • 𝟙 G) ≫ f = ((p : ℤ_[p]) • 𝟙 G) ≫ 0 := by
    rw [Linear.smul_comp, Category.id_comp, e, Limits.comp_zero]
  refine hom_ext fun n => BialgHom.ext fun a => Test.mulP_injective G n ?_
  obtain ⟨b, rfl⟩ := H.res_surjective n a
  rw [← res_app, ← res_app, mulP_res, mulP_res, ← prime_smul_id_app, ← prime_smul_id_app]
  exact congrArg (fun g => Hom.app g (n + 1) b) e'
end GlobalTheory.PDivGroup
