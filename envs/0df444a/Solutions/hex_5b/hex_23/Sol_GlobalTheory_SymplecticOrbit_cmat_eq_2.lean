-- Prove2me | solution 2 for GlobalTheory.SymplecticOrbit.cmat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:35.638777+00:00
-- url     : https://prove2.me/submissions/8d3f61a6-8250-4b7b-830c-ab394e8c2579

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}
theorem solution (γ : Sp g) : cmat γ = γ.mat.map Complex.ofRealHom := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
