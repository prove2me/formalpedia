-- Prove2me | solution 3 for GroundTheory.Global.j_map_residue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:53:03.708809+00:00
-- url     : https://prove2.me/submissions/a2353413-0f6d-4c88-a694-1ed0d0a507d8

import Mathlib
import Definitions.hex_cd.hex_05.Def_GroundTheory_GlobalFields_ComplexMultiplication_PrimeLocalization
import Definitions.hex_38.hex_45.Def_GroundTheory_GlobalFields_ComplexMultiplication_GoodReductionAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
variable {L : Type*} [Field L] [NumberField L]
theorem solution {R : Type*} [CommRing R] [IsLocalRing R] (W : WeierstrassCurve R)
    [W.IsElliptic] : (W.map (residue R)).j = residue R W.j := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold W.map; try unfold residue; try unfold W.j; first | rfl | ring | abel | norm_num | simp_all | grind)
