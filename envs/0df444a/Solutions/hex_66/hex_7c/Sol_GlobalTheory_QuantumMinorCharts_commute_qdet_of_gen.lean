-- Prove2me | solution 1 for GlobalTheory.QuantumMinorCharts.commute_qdet_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:28:07.380686+00:00
-- url     : https://prove2.me/submissions/c8e2b90f-1c35-42c2-ac15-53b225fabeb3

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_4b.hex_71.Thm_GlobalTheory_QuantumMinorCharts_qminor_def
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
variable {A : Type} [Ring A]
variable [Algebra ℂ A] {n : ℕ}
namespace GlobalTheory.QuantumMinorCharts
theorem _root_.solution {e : Fin n → Fin n → A} {x : A} (hx : ∀ i j, Commute (e i j) x) (u : ℂ) :
    Commute (qdet e u) x := by
  rw [show qdet e u = qminor e id id u from rfl, qminor_def]
  refine Commute.sum_left _ _ _ fun σ _ => Commute.mul_left (Int.cast_commute _ _) (Commute.list_prod_left _ _ ?_)
  intro y hy
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
  unfold Tm
  refine Commute.add_left ?_ (hx _ _)
  split_ifs
  · exact Algebra.commutes _ _
  · exact Commute.zero_left _
end GlobalTheory.QuantumMinorCharts
