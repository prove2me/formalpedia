-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:42:44.516556+00:00
-- url     : https://prove2.me/submissions/03b33af5-fe8b-4a02-bc13-6bcccf83eb43

import Definitions.hex_83.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PropertySubmoduleWeightEntryComponent
import Definitions.hex_e2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SubstitutionPreservesOfGenerators
import Theorems.hex_46.hex_54.Thm_Formalism_MainNotions_G_GLWeightTheory_sum_weightComponents
import Theorems.hex_3b.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_substitution_preserves_of_generators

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
  {L : Type} [Field L] (φ : R →+* L) (W : Submodule R (MvPolynomial (ι × Fin n) R))
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (hTo : TorusActsThroughWeight) (hGr : BinomialStableContainsComponents) (hW : ∀ a k, ∀ x ∈ W, binomPol R LL S a k x ∈ W)
    (D : Fin n → Lˣ) :
    SubstitutionPreservesExtension LL S φ W (Matrix.diagonal fun a => ((D a : Lˣ) : L)) (Matrix.diagonal fun a => (((D a)⁻¹ : Lˣ) : L)) := by
  apply substitution_preserves_of_generators
  intro w hw
  rw [sum_weightComponents LL S w, map_sum]
  refine Submodule.sum_mem _ fun nu _ => ?_
  have hc : weightComponent LL S nu w ∈ W := hGr R ι LL n S W hW w hw nu
  have key : matrixSubst LL S φ (Matrix.diagonal fun a => ((D a : Lˣ) : L))
      (Matrix.diagonal fun a => (((D a)⁻¹ : Lˣ) : L)) (weightComponent LL S nu w) =
      MvPolynomial.C (((∏ a, D a ^ (nu a) : Lˣ) : L)) * MvPolynomial.map φ (weightComponent LL S nu w) := by
    rw [weightComponent, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : wtS LL S m = nu := (Finset.mem_filter.1 hm).2
    rw [hTo R L ι LL n S φ D m, MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, hm', mul_comm]
  rw [key, ← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hc, rfl⟩)
end Formalism.MainNotions.G.GLWeightTheory
