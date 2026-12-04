-- Prove2me | solution 1 for GlobalTheory.T.coords_multiplicative_conjugation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:03.968383+00:00
-- url     : https://prove2.me/submissions/fba008c4-7aa6-4577-9641-e80dfaf922e5

import Mathlib
import Definitions.hex_5c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsMultiplicativeConjugation
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsMultiplicativeConjugationStatement
import Theorems.hex_bd.hex_4a.Thm_GlobalTheory_QhtUnip_crd_mul_one_mat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {m : ℕ} (J : Matrix (Fin (m + 2)) (Fin (m + 2)) E) (H : Plane E (m + 2) m),
    IsUnit (basQ H).det → (∀ g h : UA σ J, crd H (g * h) = crd H g * crd H h) ∧ crd H (1 : UA σ J) = 1 ∧
      ∀ g : UA σ J, mat g = incM F (basQ H) * (crd H g).submatrix (ixE m) (ixE m) * (incM F (basQ H))⁻¹ := by
  first | exact @GlobalTheory.QhtUnip.crd_mul_one_mat | exact GlobalTheory.QhtUnip.crd_mul_one_mat | (intros; apply GlobalTheory.QhtUnip.crd_mul_one_mat <;> assumption)
end _root_.GlobalTheory.T
