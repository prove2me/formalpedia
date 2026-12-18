-- Prove2me | solution 1 for P2M_GlobalTheory_RingChain_FrobLin_iff_univ__49389b3eb088
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:50:11.86071+00:00
-- url     : https://prove2.me/submissions/430c64a8-74e1-401f-ab22-c0b1f69cb100

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Theorems.hex_f7.hex_41.Thm_GlobalTheory_RingChain_FrobLin_iff_univ
import Theorems.hex_d4.hex_ec.Thm_Formalism_HC_Der_exists_frob
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.FrobLin
variable {A : Type} [CommRing A]
variable {p q : ℕ} {M N N' : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
namespace GlobalTheory.RingChain.FrobLin
theorem _root_.solution [Fact p.Prime] (k : ℕ) (σ : M →+ N) : IsFrobLin A p (p ^ k) σ ↔ Univ A p (p ^ k) σ :=
  (exists_frob A p k).elim fun f hf => iff_univ f hf σ
end GlobalTheory.RingChain.FrobLin
