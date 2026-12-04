-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.parts_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:23:56.625304+00:00
-- url     : https://prove2.me/submissions/7f5bc531-156b-4e9d-ba65-5829ce1139a2

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_e5.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_maj_zero_right
import Theorems.hex_18.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_es_fix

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution
    (hA : ∀ s v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (A.es s *ᵥ x) y =
      majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (A.es s *ᵥ y))
    (hO1 : ∀ s, A.es s * A.es s = A.es s) (hO2 : ∀ s t, s ≠ t → A.es s * A.es t = 0)
    (P : Matrix (Fin A.Dg) (Fin A.Dg) K) (hc : ∀ s, A.es s * P = P * A.es s) (s t : A.S) (hst : s ≠ t) :
    Formalism.BranchingDeterminantCap.OrthAt (Pi.basisFun K (Fin A.Dg)) A.Xg (A.partLat (P * A.es s)) (A.partLat (P * A.es t)) := by
  intro v x hx y hy
  rw [← es_fix A hO1 P s (hc s) hx.2, ← es_fix A hO1 P t (hc t) hy.2, hA, Matrix.mulVec_mulVec, hO2 s t hst,
    Matrix.zero_mulVec]
  exact maj_zero_right A.Xg v x
end Formalism.L2.GlobalTheoryTheory.DivPassage2
