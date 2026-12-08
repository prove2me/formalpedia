-- Prove2me | solution 2 for Formalism.HermitianLatticesTheory.neighbourConstruct_mem_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:46:45.927933+00:00
-- url     : https://prove2.me/submissions/852084ff-d224-4234-8186-fc5975f75b8f

import Mathlib
import Definitions.hex_9b.hex_a4.Def_Formalism_HermitianLattices_NeighbourConstruct
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_f9.hex_07.Def_Formalism_HermitianLattices_HermitianLatticesProofs_NeighbourBasic
import Definitions.hex_47.hex_2e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_NeighbourConstruct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open nonZeroDivisors
open Formalism Formalism.HermitianLatticesTheory
variable {R K V : Type*} [CommRing R] [Field K] [StarRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
theorem solution (h : V →ₗ⋆[K] V →ₗ[K] K) (P : Ideal R) (L : Submodule R V)
    (x y : V) : y ∈ neighbourCore h P L x ↔
      y ∈ L ∧ ∃ t ∈ conjIdeal (K := K) P, algebraMap R K t = h x y := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
