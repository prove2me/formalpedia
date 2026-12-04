-- Prove2me | solution 1 for GlobalTheory.CobEdges.mvPowerSeriesMap_evalTwoGroups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:49.989057+00:00
-- url     : https://prove2.me/submissions/755d30f1-262d-4ce2-b274-901ce44abb9a

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
import Theorems.hex_10.hex_da.Thm_GlobalTheory_CobEdges_elim_const
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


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
theorem _root_.solution {S : Type} [CommRing S] (h : R →+* S) (c : MvPowerSeries (Fin d ⊕ Fin d) R)
    {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) :
    map h (at2 c u v) = at2 (map h c) (fun i => map h (u i)) (fun i => map h (v i)) := by
  unfold at2
  rw [map_subst (hasSubst_of_constantCoeff_zero (elim_const hu hv))]
  congr 1
  funext s
  cases s <;> rfl
end GlobalTheory.CobEdges
