-- Prove2me | solution 2 for GlobalTheory.FullFlag.map_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:04:33.493653+00:00
-- url     : https://prove2.me/submissions/ad8c2a81-a7b7-472b-8ab0-65ed14137213

import Mathlib
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAdaptedOfIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module TensorProduct
open GlobalTheory
noncomputable section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
open GlobalTheory.FullFlag
variable {n : ℕ}
theorem solution {M' : Type*} [AddCommGroup M'] [Module R M'] (F : FullFlag R M n)
    (e : M ≃ₗ[R] M') (k : Fin (n + 1)) : (F.map e).sub k = (F.sub k).map e.toLinearMap := by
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
  | (try unfold F.map; try unfold sub; try unfold F.sub; first | rfl | omega | ring | norm_num | simp_all | grind)
