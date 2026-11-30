-- Prove2me | solution 1 for GlobalTheory.Shin.HcGal.hc_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:46.24286+00:00
-- url     : https://prove2.me/submissions/3f6faded-1e7a-42a2-9182-8bc6749bdaaf

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLFieldAutomorphism
import Theorems.hex_7e.hex_f9.Thm_GlobalTheory_Shin_HcGal_gal_id
import Theorems.hex_72.hex_dd.Thm_GlobalTheory_Shin_HcGal_tlG_gal
import Theorems.hex_cb.hex_ab.Thm_GlobalTheory_Shin_HcGal_brG_gal
import Theorems.hex_6e.hex_72.Thm_GlobalTheory_Shin_HcGal_inPar_gal
import Theorems.hex_ce.hex_39.Thm_GlobalTheory_Shin_HcGal_gal_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcGal
variable {F F' : Type} [Field F] [Field F']
namespace GlobalTheory.Shin.HcGal
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (t : F ≃+* F) (a b n : ℕ) (α : GL (Fin a) F → ℂ)
    (β : GL (Fin b) F → ℂ) (x : GL (Fin n) F), hc a b α β n (gal (t : F →+* F) n x) =
    hc a b (fun y => α (gal (t : F →+* F) a y)) (fun y => β (gal (t : F →+* F) b y)) n x := by
  intro F _ _ t a b n α β x
  unfold hc hcTw
  congr 1
  symm
  refine finsum_eq_of_bijective (gal (t : F →+* F) n) (gal_bijective t n) fun y => ?_
  rw [gal_id, gal_id, ← map_inv, ← map_mul, ← map_mul, tlG_gal, brG_gal]
  simp only [inPar_gal]
end GlobalTheory.Shin.HcGal
