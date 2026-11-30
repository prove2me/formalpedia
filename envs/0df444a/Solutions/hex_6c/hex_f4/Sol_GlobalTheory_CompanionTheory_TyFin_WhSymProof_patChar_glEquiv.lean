-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.WhSymProof.patChar_glEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:03:58.463399+00:00
-- url     : https://prove2.me/submissions/96b53990-e510-4e68-8536-886446018da2

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_fd.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetry
import Theorems.hex_68.hex_5d.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_glEquiv_entry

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
namespace GlobalTheory.CompanionTheory.TyFin.WhSymProof
theorem _root_.solution (E : κ → κ → K) (ψ₀ : AddChar K ℂ) (e : ι ≃ κ) (x : GL ι K) :
    patChar E ψ₀ (glEquiv K e x) = patChar (fun i j => E (e i) (e j)) ψ₀ x := by
  unfold patChar
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [glEquiv_entry]
end GlobalTheory.CompanionTheory.TyFin.WhSymProof
