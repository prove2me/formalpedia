-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.map_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:53:21.63634+00:00
-- url     : https://prove2.me/submissions/c7a44bbb-4d44-4534-a1f6-0f94035cdcee

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
omit [NumberField E]
variable {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E} {Φ : Matrix (Fin k) (Fin n) E}
omit [NumberField F]
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] (h1 : S * Φ = 1) :
    S.map (inclR (F := F) R) * Φ.map (inclR (F := F) R) = 1 := by
  rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.AdelicU.SelfDual
