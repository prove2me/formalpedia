-- Prove2me | solution 3 for GlobalTheory.IntegralityCompare.map_mul_map_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:42:17.128925+00:00
-- url     : https://prove2.me/submissions/d3c9951d-47d8-4825-ac7d-15a99dc4519f

import Mathlib
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicFormFnInvIffTwistedSubstitutionMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntegralityCompare
open MvPolynomial Formalism.L2.Forms
theorem solution {E ι : Type} [Field E] {n : ℕ} (emb : ι → E →+* ℂ) (M : GL (Fin n) E) (τ : ι) :
    (M : Matrix (Fin n) (Fin n) E).map (emb τ) *
      ((M⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map (emb τ) = 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold map; try unfold emb; first | rfl | omega | ring | norm_num | simp_all | grind)
