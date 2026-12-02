-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_union_split
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:46:49.447168+00:00
-- url     : https://prove2.me/submissions/1c1e0df9-1f6c-4094-be0a-526fde9fc2a0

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
theorem _root_.solution (h : S ⊆ T) (a b : Fin m) (G : MvPolynomial (Fin N × Fin k) F) :
    glOpsE F LL T e a b G = glOpsE F LL S e a b G + glOpsE F LL (T \ S) e a b G  := by
  classical
  unfold Formalism.MainNotions.CovariantDegrees.glOpsE
  rw [← LinearMap.add_apply, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  by_cases hS : l ∈ S
  · have hT := h hS
    simp [hS, hT]
  · by_cases hT : l ∈ T
    · simp [hS, hT]
    · simp [hS, hT]

