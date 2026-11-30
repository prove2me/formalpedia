-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.hc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:54:29.698877+00:00
-- url     : https://prove2.me/submissions/1229ca57-1cc3-4578-9864-58c4ae572ae3

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_3d.hex_c6.Thm_GlobalTheory_Shin_HcAssoc_gal_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcAssoc
theorem _root_.solution [Fintype F] (a b : ℕ) (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ) (n : ℕ) (x : GL (Fin n) F) :
    hc a b α β n x = (Nat.card {p : GL (Fin n) F // InPar a p} : ℂ)⁻¹ *
      hcT a b (fun u v => α u * β v) n x := by
  simp only [hc, hcTw, hcT, gal_id, finsum_eq_sum_of_fintype]
end GlobalTheory.Shin.HcAssoc
