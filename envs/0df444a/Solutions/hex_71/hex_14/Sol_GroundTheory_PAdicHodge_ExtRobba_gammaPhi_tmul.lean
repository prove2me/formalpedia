-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.gammaPhi_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:10:22.1134+00:00
-- url     : https://prove2.me/submissions/dc8e6217-23e3-4ee8-b0ff-652cde064de9

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma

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
variable (a : ℕ) (σ : normInteger K →+* normInteger K)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) (w : WittOver p ι) (o : normInteger K) :
    gammaPhi p ι a σ hσ (w ⊗ₜ o) = wittOverFrob p ι a w ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] σ o := by
  have h := Algebra.TensorProduct.lift_tmul (gammaPhiLeft p ι a) (gammaPhiRight p ι a σ hσ)
    (fun _ _ => Commute.all _ _) w o
  refine h.trans ?_
  change ((wittOverFrob p ι a w ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] (1 : normInteger K) : Gamma p ι) *
    ((1 : WittOver p ι) ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] σ o : Gamma p ι)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
end GroundTheory.PAdicHodge.ExtRobba
