-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.fcoord_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:47:21.463304+00:00
-- url     : https://prove2.me/submissions/9e29958c-07d5-456e-8b06-2a4aa162ab01

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_0a.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_toMatrix_mulVecLin
import Theorems.hex_89.hex_ed.Thm_Formalism_HN_PlaceOperatorNorms_fcoord_map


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
theorem _root_.solution (hX : ∀ v, IsUnit (X v).det) (v : InfinitePlace K) (M : Matrix (Fin n) (Fin n) K)
    (x : Fin n → K) :
    fcoord (Pi.basisFun K (Fin n)) X v (M *ᵥ x) = tmat X v M *ᵥ fcoord (Pi.basisFun K (Fin n)) X v x := by
  have e := Formalism.HN.PlaceOperatorNorms.fcoord_map (Pi.basisFun K (Fin n)) X (Pi.basisFun K (Fin n)) X hX v
    M.mulVecLin x
  rw [toMatrix_mulVecLin] at e
  exact e
end Formalism.L2.GlobalTheoryTheory.DivPassage2
