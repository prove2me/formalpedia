-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.WhSymProof.diagGL_conj_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:10:31.757654+00:00
-- url     : https://prove2.me/submissions/9199fc43-effa-4d2c-961a-6d97b3815b0d

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_fd.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.WhSymProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [Fintype K] [DecidableEq K]
namespace GlobalTheory.CompanionTheory.TyFin.WhSymProof
theorem _root_.solution (t : κ → Kˣ) (u : GL κ K) (i j : κ) :
    ((diagGL t * u * (diagGL t)⁻¹ : GL κ K) : Matrix κ κ K) i j =
      (t i : K) * (u : Matrix κ κ K) i j * ((t j)⁻¹ : Kˣ) := by
  have hinv : (((diagGL t)⁻¹ : GL κ K) : Matrix κ κ K) = Matrix.diagonal fun i => (((t i)⁻¹ : Kˣ) : K) := rfl
  rw [Units.val_mul, Units.val_mul, hinv]
  show ((Matrix.diagonal (fun i => (t i : K)) * (u : Matrix κ κ K)) *
    Matrix.diagonal (fun i => (((t i)⁻¹ : Kˣ) : K)) : Matrix κ κ K) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
end GlobalTheory.CompanionTheory.TyFin.WhSymProof
