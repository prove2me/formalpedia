-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.mem_map_of_algHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:36.68002+00:00
-- url     : https://prove2.me/submissions/928007fd-b9ef-4f3c-84ba-a91547da4e9c

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S'] (I : Ideal A)
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution {B : Type} [CommRing B] [Algebra A B] (f : S →ₐ[A] B) {s : S} {a : A}
    (h : s - algebraMap A S a ∈ I.map (algebraMap A S)) : f s - algebraMap A B a ∈ I.map (algebraMap A B) := by
  have e : (f : S →+* B).comp (algebraMap A S) = algebraMap A B := f.comp_algebraMap
  have h2 := Ideal.mem_map_of_mem (f : S →+* B) h
  rw [Ideal.map_map, e, map_sub] at h2
  simpa using h2
end LateralTheory.CohomologicalPurity.Hz
