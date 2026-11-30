-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.eq_one_of_unip_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:55:15.667193+00:00
-- url     : https://prove2.me/submissions/485e9565-8c52-49b1-94e0-8c0afd59c5b8

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {n : ℕ} {g : GL (Fin n) R} (hu : g ∈ unipB R (Fin n))
    (hb : ∀ i j : Fin n, i < j → (g : Matrix (Fin n) (Fin n) R) i j = 0) : g = 1 := by
  have h := (mem_unipB R).1 hu
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hb i j hij, Units.val_one, Matrix.one_apply_ne (ne_of_lt hij)]
  · rw [h.2 i, Units.val_one, Matrix.one_apply_eq]
  · rw [h.1 i j hij, Units.val_one, Matrix.one_apply_ne (ne_of_gt hij)]
end DiscreteGroups.sglob.DzFp
