-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.gammaRed_eq_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:53:16.969099+00:00
-- url     : https://prove2.me/submissions/cf57da9a-9486-4e97-ab7f-f36345793cb2

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_12.hex_12.Thm_GroundTheory_PAdicHodge_ExtRobba_eq_sum_tmul
import Theorems.hex_5a.hex_8e.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaRed_tmul_unif_pow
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
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (x : Gamma p ι) :
    gammaRed p ι x = (WittOver.equiv p ι ((gammaBasis p ι hϖ).repr x (fin0 p hϖ))).coeff 0 := by
  conv_lhs => rw [eq_sum_tmul p ι hϖ x]
  rw [map_sum, Finset.sum_eq_single (fin0 p hϖ)]
  · simp [fin0]
  · intro j _ hj
    exact gammaRed_tmul_unif_pow p ι hϖ _ fun h => hj (Fin.ext h)
  · simp
end GroundTheory.PAdicHodge.ExtRobba
