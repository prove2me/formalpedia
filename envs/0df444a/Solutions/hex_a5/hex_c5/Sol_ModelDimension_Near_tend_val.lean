-- Prove2me | solution 1 for ModelDimension.Near.tend_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:32:40.208013+00:00
-- url     : https://prove2.me/submissions/9d753590-ad48-48fa-9c5d-0d1775ba69f0

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ModelDimension.Near
open Formalism.L2.Pj Filter Topology
section Lin
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {n r : ℕ}
variable {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]
end Lin
section Close
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}
private theorem mem_closeF_lemma {P : Set (S →+* K)} (F : Finset S) (n : ℕ)
    (h : ∀ ψ' : S →+* K, (∀ s ∈ F, ψ' s = ψ s ∨ (n : ℤ) ≤ vV V (ψ' s - ψ s)) → ψ' ∈ P) : P ∈ closeF V ψ :=
  ⟨F, n, h⟩
private theorem valV_lt_of_vV_lt_lemma_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : vV V y < vV V x) :
    valV V x < valV V y := by
  unfold vV at h
  exact (WithZero.log_lt_log (valV_ne_zero hx) (valV_ne_zero hy)).mp (by omega)
end Close
end ModelDimension.Near
end
end

set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}
namespace ModelDimension.Near
theorem _root_.solution (s : S) : Tend V ψ (fun ψ' => ψ' s) (ψ s) := by
  intro c hc
  refine mem_closeF_lemma {s} (vV V c + 1).toNat fun ψ' h => ?_
  show valV V (ψ' s - ψ s) < valV V c
  have hc0 : 0 < valV V c := zero_lt_iff.mpr (valV_ne_zero hc)
  by_cases hd : ψ' s - ψ s = 0
  · rw [hd, map_zero]
    exact hc0
  · rcases h s (Finset.mem_singleton_self s) with h1 | h1
    · exact absurd (sub_eq_zero.mpr h1) hd
    · apply valV_lt_of_vV_lt_lemma_2 hd hc
      have h2 := Int.self_le_toNat (vV V c + 1)
      omega
end ModelDimension.Near
