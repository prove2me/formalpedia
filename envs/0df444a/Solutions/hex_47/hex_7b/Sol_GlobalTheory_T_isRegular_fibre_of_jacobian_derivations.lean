-- Prove2me | solution 1 for GlobalTheory.T.isRegular_fibre_of_jacobian_derivations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:30:53.606344+00:00
-- url     : https://prove2.me/submissions/a6a67220-f09c-4127-984e-3fcb74c261cb

import Mathlib
import Definitions.hex_93.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularFibreOfJacobianDerivations
import Mathlib
import Definitions.hex_12.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularFibreOfJacobianDerivationsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_93.hex_08.Thm_GlobalTheory_regular_fibre_of_jacobian
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S T K : Type) [CommRing S] [CommRing T] [Algebra S T] [IsRegularRing T] [Field K] [Algebra S K] (Q : Ideal S), RingHom.ker (algebraMap S K) = Q → (∀ y : K, ∃ a b : S, b ∉ Q ∧ y * algebraMap S K b = algebraMap S K a) → ∀ (h : ℕ) (f : Fin h → S) (g : S) (d : Fin h → Derivation ℤ S S) (D : Fin h → Derivation ℤ T T), (∀ i x, D i (algebraMap S T x) = algebraMap S T (d i x)) → g ∉ Q → (∀ j, f j ∈ Q) → (∀ x ∈ Q, g * x ∈ Ideal.span (Set.range f)) → (Matrix.of fun i j => d i (f j)).det ∉ Q → IsRegularRing (T ⊗[S] K) := by
  first | exact @GlobalTheory.regular_fibre_of_jacobian | exact GlobalTheory.regular_fibre_of_jacobian | (intros; apply GlobalTheory.regular_fibre_of_jacobian <;> assumption)
end _root_.GlobalTheory.T
