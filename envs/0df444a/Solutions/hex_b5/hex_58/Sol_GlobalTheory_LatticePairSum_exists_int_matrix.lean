-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.exists_int_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:41.621808+00:00
-- url     : https://prove2.me/submissions/d4afdb7f-11cc-47a0-b967-b84cfb885f84

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Theorems.hex_bd.hex_37.Thm_GlobalTheory_LatticePairSum_incl_apply
import Theorems.hex_19.hex_78.Thm_GlobalTheory_LatticePairSum_stdLat_eq_range
import Theorems.hex_35.hex_56.Thm_GlobalTheory_LatticePairSum_mem_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
variable {O K}
namespace GlobalTheory.LatticePairSum
theorem _root_.solution (X : Matrix (Fin r) (Fin r) K) (h : lat O K X ≤ stdLat O K r) :
    ∃ X₀ : Matrix (Fin r) (Fin r) O, X₀.map (algebraMap O K) = X := by
  classical
  have hc : ∀ j, ∃ y : Fin r → O, incl O K r y = X.mulVec (Pi.single j 1) := by
    intro j
    have h1 : X.mulVec (Pi.single j 1) ∈ lat O K X := by
      rw [mem_lat]
      refine ⟨Pi.single j 1, ?_⟩
      congr 1
      funext i
      rw [incl_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    have h2 := h h1
    rw [stdLat_eq_range] at h2
    exact h2
  choose y hy using hc
  refine ⟨Matrix.of fun i j => y j i, ?_⟩
  ext i j
  have := congrFun (hy j) i
  rw [incl_apply] at this
  simpa using this
end GlobalTheory.LatticePairSum
