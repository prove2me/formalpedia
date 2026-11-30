-- Prove2me | solution 1 for GlobalTheory.SteinFibre.coheight_ne_zero_of_mem_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:24.566778+00:00
-- url     : https://prove2.me/submissions/2430c2e0-991d-45ce-a28a-d8d88f3ed450

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_d7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFinite
import Theorems.hex_cb.hex_4d.Thm_GlobalTheory_SteinFibre_genericPoint_mem_basicOpen
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_SteinFibre_mem_under_iff
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] {t : Γ(X, ⊤)} (ht : t ≠ 0)
    {z : X} (hz : t ∈ under z) : Order.coheight z ≠ 0 := by
  intro h0
  have hmax : IsMax z := Order.coheight_eq_zero.1 h0
  have hg : z ⤳ genericPoint X := hmax (genericPoint_specializes z)
  have heq : z = genericPoint X := (hg.antisymm (genericPoint_specializes z)).eq
  have := genericPoint_mem_basicOpen t ht
  rw [← heq, X.mem_basicOpen t z trivial] at this
  exact (mem_under_iff z t).1 hz this
end GlobalTheory.SteinFibre
