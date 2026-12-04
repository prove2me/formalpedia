-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.standard_basis_z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:32:21.69084+00:00
-- url     : https://prove2.me/submissions/67fd7348-25eb-4b1b-8564-93ae1b9b7dc7

import Mathlib
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_ff.hex_ac.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_KronDetScalar
import Definitions.hex_9d.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_Inhabit
import Definitions.hex_9f.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_GramMatrixDuality
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Theorems.hex_3d.hex_31.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_gramZ_zOf
import Theorems.hex_a0.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_stdGram_det_ne
import Theorems.hex_84.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_exists_weylBasis
import Theorems.hex_31.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_log_kron


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module MvPolynomial
open scoped Matrix TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution : ZBasisStd := by
  classical
  intro ι _ n lam
  choose r e hr using fun τ => exists_weylBasis n (lam τ).natW (natW_anti (lam τ))
  refine ⟨zOf lam e, fun τ => -Real.log ((stdGram (lam τ).natW (e τ)).det : ℝ) / r τ, ⟨fun τ => ⟨0, hr τ⟩⟩,
    fun τ => ⟨r τ, e τ, hr τ, rfl⟩, ?_⟩
  have hdet : ∀ τ, ((stdGram (lam τ).natW (e τ)).map (Rat.cast : ℚ → ℝ)).det = (((stdGram (lam τ).natW (e τ)).det : ℚ) : ℝ) :=
    fun τ => (RingHom.map_det (Rat.castHom ℝ) _).symm
  have h := log_kron (fun τ => (stdGram (lam τ).natW (e τ)).map (Rat.cast : ℚ → ℝ))
    (fun τ => by rw [hdet τ]; exact_mod_cast stdGram_det_ne (natW_anti (lam τ)) (e τ)) hr
  rw [gramZ_zOf, neg_div]
  show -(Real.log (kron fun τ => (stdGram (lam τ).natW (e τ)).map (Rat.cast : ℚ → ℝ)).det /
    (Fintype.card (∀ τ, Fin (r τ)) : ℝ)) = _
  rw [h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun τ _ => by rw [hdet τ]; exact (neg_div _ _).symm
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
