-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.opN_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:23:47.758624+00:00
-- url     : https://prove2.me/submissions/38a028a3-e86c-443f-8a11-fb850476f8b2

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_d8.hex_7d.Thm_Formalism_HN_PlaceOperatorNorms_cnorm_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ} (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution {T : Matrix (Fin n) (Fin n) ℂ} (h : Contr T) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin T)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  have e1 : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin T)) a‖ = cnorm (T *ᵥ WithLp.ofLp a) := by
    rw [Formalism.HN.PlaceOperatorNorms.cnorm_eq]; try rfl
  have e2 : ‖a‖ = cnorm (WithLp.ofLp a) := by rw [Formalism.HN.PlaceOperatorNorms.cnorm_eq]; try rfl
  rw [e1, e2, one_mul]
  exact h _
end Formalism.L2.GlobalTheoryTheory.DivPassage2
