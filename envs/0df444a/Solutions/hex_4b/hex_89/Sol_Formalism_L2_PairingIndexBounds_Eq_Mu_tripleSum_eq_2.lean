-- Prove2me | solution 2 for Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:53:48.945797+00:00
-- url     : https://prove2.me/submissions/f488e7e6-4e94-4032-aec9-378997962f88

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_86.hex_00.Thm_Formalism_L2_Th1_H_Tri_tripleSum_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (H : Sesq V) (α : V → ℂ) (Λ₁ : AddSubgroup V) (S₂ S₃ : Finset V) :
    tripleSum H α Λ₁ S₂ S₃ = ∑ z ∈ S₃, ∑ y ∈ S₂, tf H α Λ₁ z y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
