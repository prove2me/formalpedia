-- Prove2me | solution 2 for ReciprocityTheory.Coh.smulHom_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:40.908069+00:00
-- url     : https://prove2.me/submissions/e65c19ba-3a68-4bc3-bdb0-4ee1a2b28874

import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3b.hex_e4.Def_ReciprocityTheory_GroupCohomology_ConnNatHolds
import Definitions.hex_18.hex_ef.Def_ReciprocityTheory_GroupCohomology_IsSuccSubset
import Definitions.hex_76.hex_64.Def_ReciprocityTheory_GroupCohomology_FinGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open Cx Function
universe u
variable {R : Type u} [CommRing R] (t : R) {A : ℕ → Cx R} {τ : ∀ m, Hom (A (m + 1)) (A m)}
  {L : Cx R} {π : ∀ m, Hom L (A m)}
theorem solution (L : Cx R) (t : R) (n : ℕ) (x : L.X n) : (smulHom L t).f n x = t • x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
