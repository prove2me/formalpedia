-- Prove2me | solution 3 for GlobalTheory.AdelicU.SelfDual.mem_dualGlob
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:06:06.764908+00:00
-- url     : https://prove2.me/submissions/b06f5023-468a-478f-af26-a79d743c7e56

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
omit [NumberField F] [NumberField E]
theorem solution {L : Submodule (𝓞 E) (Fin n → E)} {y : Fin n → E} :
    y ∈ dualGlob σ J L ↔ ∀ x ∈ L, hE σ J x y ∈ (algebraMap (𝓞 E) E).range := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold dualGlob; try unfold algebraMap; try unfold range; first | tauto | simp_all | grind | aesop)
