-- Prove2me | solution 1 for GlobalTheory.CobEdges.killCompl_powerSeriesEvalTwoGroups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:44:50.161674+00:00
-- url     : https://prove2.me/submissions/33bf3be0-2e7b-4ce3-b6f1-8dc299985ace

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
import Theorems.hex_4d.hex_03.Thm_GlobalTheory_CobEdges_kill_subst
import Theorems.hex_10.hex_da.Thm_GlobalTheory_CobEdges_elim_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R]
variable {d : ℕ} {τ : Type}
namespace GlobalTheory.CobEdges
theorem _root_.solution {σ : Type} [Finite τ] (e : σ ↪ τ) (c : MvPowerSeries (Fin d ⊕ Fin d) R)
    {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) :
    killCompl e (at2 c u v) = at2 c (fun i => killCompl e (u i)) (fun i => killCompl e (v i)) := by
  unfold at2
  rw [kill_subst e (elim_const hu hv)]
  congr 1
  funext s
  cases s <;> rfl
end GlobalTheory.CobEdges
