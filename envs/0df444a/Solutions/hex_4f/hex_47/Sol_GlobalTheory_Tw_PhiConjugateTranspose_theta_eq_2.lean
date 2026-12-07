-- Prove2me | solution 2 for GlobalTheory.Tw.PhiConjugateTranspose.theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:29.712753+00:00
-- url     : https://prove2.me/submissions/c788cc61-ad38-4c39-8543-79fae451c38a

import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_85.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryTwistInvolutionGLProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Tw Matrix
open GlobalTheory GlobalTheory.Tw GlobalTheory.Tw.PhiConjugateTranspose
variable {n : ℕ} {R : Type} [CommRing R]
variable [StarRing R]
theorem solution (g : Matrix (Fin n) (Fin n) R) : theta g = Phi n R * (g⁻¹)ᴴ * (Phi n R)ᵀ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
