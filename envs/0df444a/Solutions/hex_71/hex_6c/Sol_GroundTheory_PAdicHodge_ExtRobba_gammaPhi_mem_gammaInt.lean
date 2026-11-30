-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.gammaPhi_mem_gammaInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:00:00.01819+00:00
-- url     : https://prove2.me/submissions/fcb34864-7c79-4f3c-b4c4-f75b12098a76

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_46.hex_10.Thm_GroundTheory_PAdicHodge_ExtRobba_tmul_mem_gammaInt
import Theorems.hex_5d.hex_1a.Thm_GroundTheory_PAdicHodge_ExtRobba_wittOverFrob_mem_wittOverInt
import Theorems.hex_71.hex_14.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPhi_tmul
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply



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
variable (a : ℕ) (σ : normInteger K →+* normInteger K)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) {x : Gamma p ι} (hx : x ∈ gammaInt p ι) :
    gammaPhi p ι a σ hσ x ∈ gammaInt p ι := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨w, hw, o, rfl⟩ := hx
    rw [gammaPhi_tmul]
    exact tmul_mem_gammaInt p ι (wittOverFrob_mem_wittOverInt p ι a hw) _
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
end GroundTheory.PAdicHodge.ExtRobba
