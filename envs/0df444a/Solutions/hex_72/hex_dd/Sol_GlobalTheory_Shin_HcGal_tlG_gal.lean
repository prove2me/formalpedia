-- Prove2me | solution 1 for GlobalTheory.Shin.HcGal.tlG_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:44.200875+00:00
-- url     : https://prove2.me/submissions/82c45b22-1a5e-4dab-9374-541cafb760f3

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLFieldAutomorphism
import Theorems.hex_99.hex_4c.Thm_GlobalTheory_Shin_HcGal_gal_coe
import Theorems.hex_bc.hex_ba.Thm_GlobalTheory_Shin_HcGal_ent_map
import Theorems.hex_f7.hex_bc.Thm_GlobalTheory_Shin_HcGal_toG_map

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
theorem _root_.solution (t : F →+* F') (a : ℕ) {n : ℕ} (x : GL (Fin n) F) :
    tlG a (gal t n x) = gal t a (tlG a x) := by
  unfold tlG
  rw [← toG_map, gal_coe]
  congr 1
  ext i j
  simp only [tl, Matrix.map_apply, ent_map]
end GlobalTheory.Shin.HcGal
