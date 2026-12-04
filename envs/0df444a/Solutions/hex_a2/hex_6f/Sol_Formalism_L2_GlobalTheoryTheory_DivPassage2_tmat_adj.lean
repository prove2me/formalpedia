-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.tmat_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:23:59.024159+00:00
-- url     : https://prove2.me/submissions/6d132802-465d-49ce-bdcd-3336421d18b2

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_6b.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_fcoord_mulVec
import Theorems.hex_30.hex_82.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_maj_eq
import Theorems.hex_10.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_mat_eq_of_form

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
theorem _root_.solution (hX : ∀ v, IsUnit (X v).det) (v : InfinitePlace K) (M N : Matrix (Fin n) (Fin n) K)
    (h : ∀ x y, majAt (Pi.basisFun K (Fin n)) X v (M *ᵥ x) y = majAt (Pi.basisFun K (Fin n)) X v x (N *ᵥ y)) :
    (tmat X v M)ᴴ = tmat X v N := by
  apply mat_eq_of_form X hX v
  intro x y
  have e := h x y
  rw [maj_eq, maj_eq, fcoord_mulVec X hX, fcoord_mulVec X hX, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec] at e
  exact e
end Formalism.L2.GlobalTheoryTheory.DivPassage2
