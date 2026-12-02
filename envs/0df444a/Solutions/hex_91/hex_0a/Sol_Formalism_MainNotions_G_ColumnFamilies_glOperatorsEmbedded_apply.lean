-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_apply
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:52:54.949149+00:00
-- url     : https://prove2.me/submissions/14864535-a1c5-450c-8c67-859087e6a29e

import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {F : Type} [Field F] {N m m' k : ℕ} (LL : Letters (Fin N)) (S T : Set (Fin N)) (e : Fin m → Fin k)
  (e' : Fin m' → Fin k)
open Classical
theorem _root_.solution (a b : Fin m) (G : MvPolynomial (Fin N × Fin k) F) :
    glOpsE F LL S e a b G =
      ∑ l : Fin N, if l ∈ S then (if LL.vec l then X (l, e a) * pderiv (l, e b) G
        else -(X (l, e b) * pderiv (l, e a) G)) else 0  := by
  classical
  unfold Formalism.MainNotions.CovariantDegrees.glOpsE
  first | rw [LinearMap.sum_apply] | simp only [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hS : l ∈ S <;> by_cases hv : LL.vec l = true <;> simp [hS, hv]

