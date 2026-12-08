-- Prove2me | solution 3 for UpperTheory.V.Fr.Box.map_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:27:29.056173+00:00
-- url     : https://prove2.me/submissions/284fc0c6-5172-49e3-8dc4-a36c17d9f649

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Theorems.hex_30.hex_e8.Thm_UpperTheory_V_Fr_NRep_map_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k]
variable {F : Frame l k} {n : ℕ}
open UpperTheory.V.Fr.Box
variable {C C' : Type} [CommRing C] [CommRing C']
theorem solution {C'' : Type} [CommRing C''] (f : C →+* C') (f' : C' →+* C'') (B : Box F n C) :
    (B.map f).map f' = B.map (f'.comp f) := by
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
  | (try unfold B.map; try unfold map; try unfold f'.comp; first | rfl | ring | abel | norm_num | simp_all | grind)
