-- Prove2me | solution 2 for UpperTheory.V.Fr.mem_vertex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:48:07.690017+00:00
-- url     : https://prove2.me/submissions/4fe6d5f0-93ed-4e33-bb0b-8a171f1b2f02

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_f7.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgDefs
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
variable {C K : Type} [CommRing C] [CommRing K] [Algebra C K] (P : ℤ → Submodule C K) [SetLike.GradedMonoid P]
variable [IsLocalRing C]
variable {P}
theorem solution (h : HasVertex P) {p : lauSub P} :
    p ∈ vertex h ↔ ∃ c ∈ maximalIdeal C, algebraMap C K c = p.1.coeff 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
