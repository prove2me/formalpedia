-- Prove2me | solution 3 for NUS.liveLabels_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:51.578337+00:00
-- url     : https://prove2.me/submissions/f3532875-52b5-4b01-876c-c3f5baf9b99a

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
theorem solution {n : ℕ} {V : Type*} (B : LiveBlocks n V) (a b : Fin n) :
    liveLabels B s(a, b) = (B.owner a).toList + (B.owner b).toList := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold liveLabels; try unfold B.owner; try unfold toList; first | rfl | omega | ring | norm_num | simp_all | grind)
