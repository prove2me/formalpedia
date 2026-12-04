-- Prove2me | solution 1 for GlobalTheory.PDivGroup.convPow_prime_apply_pow_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:35:31.479495+00:00
-- url     : https://prove2.me/submissions/e1516a4a-51d6-4723-8032-1e6985a24289

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualConvPowPrimePowApplyPow
import Theorems.hex_93.hex_13.Thm_GlobalTheory_PDivGroup_frobTwistDual_frobProj
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_PDivGroup_frobTwistDual_verschiebung
import Theorems.hex_58.hex_4c.Thm_GlobalTheory_PDivGroup_prime_smul_id_app
import Theorems.hex_9b.hex_b6.Thm_GlobalTheory_PDivGroup_verschiebung_comp_relFrob
import Theorems.hex_f8.hex_10.Thm_GlobalTheory_PDiv_SemiBialgHom_map_mulBy
import Theorems.hex_f0.hex_10.Thm_GlobalTheory_PDiv_map_mulBy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.PDivGroup
namespace GlobalTheory.PDivGroup
theorem _root_.solution (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0)
    (G : PDivGroup p R) (n : ℕ) (χ : CartierDual R (G.A n)) (a : G.A n) :
    (χ ^ p) (a ^ p) = χ (mulBy R (G.A n) p a) ^ p := by
  rw [← frobTwistDual_verschiebung h (G := G) n χ, ← relFrob_app_frobProj h (G := G) n a]
  have e : (verschiebung h G).app n ((relFrob h G).app n ((frobProj h G).app n a)) =
      mulBy R _ p ((frobProj h G).app n a) := by
    rw [← prime_smul_id_app]
    exact (congrArg (fun f => Hom.app f n ((frobProj h G).app n a)) (verschiebung_comp_relFrob h G))
  rw [e, ← SemiBialgHom.map_mulBy, frobTwistDual_frobProj]
end GlobalTheory.PDivGroup
