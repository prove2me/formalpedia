-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.kronDet_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:24:45.941865+00:00
-- url     : https://prove2.me/submissions/18a1242c-3444-4e5b-97ee-7d29501683f4

import Mathlib
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_ff.hex_ac.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_KronDetScalar
import Theorems.hex_40.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_kron_smul
import Theorems.hex_e7.hex_24.Thm_Formalism_L2_Col_brpSc_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.Col
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (τ : ι) (t : ℝˣ) :
    kronDet (r := r) (Pi.mulSingle τ (brpSc ℝ t)) = (t : ℝ) ^ ((Fintype.card (∀ τ, Fin (r τ)) : ℕ) : ℤ) := by
  show (kron fun σ => (((Pi.mulSingle τ (brpSc ℝ t) : ∀ τ, GL (Fin (r τ)) ℝ) σ : GL (Fin (r σ)) ℝ) :
    Matrix (Fin (r σ)) (Fin (r σ)) ℝ)).det = _
  have h : (fun σ => (((Pi.mulSingle τ (brpSc ℝ t) : ∀ τ, GL (Fin (r τ)) ℝ) σ : GL (Fin (r σ)) ℝ) :
      Matrix (Fin (r σ)) (Fin (r σ)) ℝ)) = fun σ => (if σ = τ then (t : ℝ) else 1) • (1 : Matrix (Fin (r σ)) (Fin (r σ)) ℝ) := by
    funext σ
    by_cases hσ : σ = τ
    · subst hσ
      rw [Pi.mulSingle_eq_same, if_pos rfl, brpSc_coe]
    · rw [Pi.mulSingle_eq_of_ne hσ, if_neg hσ, one_smul]; rfl
  rw [h, kron_smul, kron_one, Finset.prod_ite_eq' Finset.univ τ, if_pos (Finset.mem_univ τ), Matrix.det_smul, Matrix.det_one, mul_one,
    zpow_natCast]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
