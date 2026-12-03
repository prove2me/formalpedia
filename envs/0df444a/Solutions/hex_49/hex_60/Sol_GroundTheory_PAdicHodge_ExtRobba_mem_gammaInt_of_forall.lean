-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.mem_gammaInt_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:02:58.298878+00:00
-- url     : https://prove2.me/submissions/e6744e3b-0db1-4de9-9d21-c0d7ce559a9f

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_4d.hex_8c.Thm_GroundTheory_PAdicHodge_ExtRobba_coeff_eq_of_sub_mem
import Theorems.hex_7a.hex_06.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittOverInt_iff
import Theorems.hex_3b.hex_bc.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_gammaInt_iff
import Theorems.hex_80.hex_4c.Thm_GroundTheory_PAdicHodge_ExtRobba_span_gammaPi_pow_eq
import Theorems.hex_4d.hex_7a.Thm_GroundTheory_PAdicHodge_ExtRobba_repr_mem_span_of_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hι : ∀ a, ‖ι a‖ ≤ 1) {x : Gamma p ι}
    (h : ∀ N : ℕ, ∃ y ∈ gammaInt p ι, x - y ∈ span {gammaPi p ι ϖ ^ N}) : x ∈ gammaInt p ι := by
  rw [mem_gammaInt_iff p ι hϖ hι]
  intro j
  rw [mem_wittOverInt_iff]
  intro n
  obtain ⟨y, hy, hxy⟩ := h (ramIdx p hϖ * (n + 1))
  rw [span_gammaPi_pow_eq p ι hϖ] at hxy
  have h1 := repr_mem_span_of_mem_span p ι hϖ hxy j
  rw [map_sub, Finsupp.sub_apply, map_sub] at h1
  rw [coeff_eq_of_sub_mem p h1 (Nat.lt_succ_self n)]
  exact (mem_wittOverInt_iff p ι).1 ((mem_gammaInt_iff p ι hϖ hι).1 hy j) n
end GroundTheory.PAdicHodge.ExtRobba
