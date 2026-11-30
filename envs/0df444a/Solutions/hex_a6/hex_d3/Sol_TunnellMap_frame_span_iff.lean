-- Prove2me | solution 1 for TunnellMap.frame_span_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:05:56.039584+00:00
-- url     : https://prove2.me/submissions/2a401c24-c9bb-4fec-bae6-38b7d06daf8c

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Theorems.hex_f2.hex_84.Thm_TunnellMap_linComb3_zero
import Theorems.hex_aa.hex_f9.Thm_TunnellMap_dot_span2_left
import Theorems.hex_ca.hex_2c.Thm_P2M_TunnellMap_OrthogonalFrame_e__orthogonal_6c82c70f8b3a
import Theorems.hex_3c.hex_85.Thm_P2M_TunnellMap_OrthogonalFrame_e__orthogonal_756a68c1a1d3
import Theorems.hex_84.hex_91.Thm_TunnellMap_OrthogonalFrame_affine_coset


set_option autoImplicit true
open TunnellMap
variable {p : Triple} (F : OrthogonalFrame p)
namespace TunnellMap
theorem _root_.solution (r : Triple) :
    (∃ a b : ℤ, r = span2 a b F.e₁ F.e₂) ↔ dot p r = 0 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    exact dot_span2_left p F.e₁_orthogonal F.e₂_orthogonal a b
  · intro hr
    obtain ⟨⟨a, b⟩, hab, -⟩ := F.affine_coset 0 r hr
    exact ⟨a, b, by rw [hab, linComb3_zero]⟩
end TunnellMap
