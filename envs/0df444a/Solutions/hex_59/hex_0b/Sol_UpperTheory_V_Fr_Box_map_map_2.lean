-- Prove2me | solution 2 for UpperTheory.V.Fr.Box.map_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:55.29793+00:00
-- url     : https://prove2.me/submissions/5e3a2992-f28d-41cb-a2e4-cbc7c59aab74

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
