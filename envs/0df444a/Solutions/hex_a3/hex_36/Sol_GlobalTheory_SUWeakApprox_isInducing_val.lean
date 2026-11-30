-- Prove2me | solution 1 for GlobalTheory.SUWeakApprox.isInducing_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:22.244796+00:00
-- url     : https://prove2.me/submissions/8cdadca3-cae0-430d-a620-bf8e96676c6a

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_9e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLocAdele
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalPointsUnitaryGroup
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.SUWeakApprox
open Matrix
open Formalism.UG hiding sigR evalV
namespace GlobalTheory.SUWeakApprox
theorem _root_.solution {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (σ : R →+* R)
    (hσ : Continuous σ) {n : ℕ} (J K : Matrix (Fin n) (Fin n) R) (hK : K * J = 1) :
    Topology.IsInducing fun u : UJ σ J => (u.1 : Matrix (Fin n) (Fin n) R) := by
  have hφ : Continuous fun m : Matrix (Fin n) (Fin n) R => (m, MulOpposite.op (K * cT σ m * J)) :=
    continuous_id.prodMk (MulOpposite.continuous_op.comp
      ((continuous_const.matrix_mul (continuous_id.matrix_map hσ).matrix_transpose).matrix_mul continuous_const))
  refine Topology.IsInducing.of_comp (Units.continuous_val.comp continuous_subtype_val) hφ ?_
  have he := (Units.isInducing_embedProduct (M := Matrix (Fin n) (Fin n) R)).comp
    (Topology.IsInducing.subtypeVal (t := (UJ σ J : Set (GL (Fin n) R))))
  suffices e : ((fun m : Matrix (Fin n) (Fin n) R => (m, MulOpposite.op (K * cT σ m * J))) ∘
      fun u : UJ σ J => (u.1 : Matrix (Fin n) (Fin n) R)) =
      fun u : UJ σ J => Units.embedProduct (Matrix (Fin n) (Fin n) R) u.1 by
    rw [e]
    exact he
  funext u
  refine Prod.ext rfl (congrArg MulOpposite.op ?_)
  have hu : cT σ u.1.1 * J * u.1.1 = J := u.2
  refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
  rw [Matrix.mul_assoc K, Matrix.mul_assoc K, hu, hK]
end GlobalTheory.SUWeakApprox
