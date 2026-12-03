-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_locallyFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:57:32.165889+00:00
-- url     : https://prove2.me/submissions/cb19c736-8667-490e-9533-a0835d5fe326

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_cb.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_mem_multidegree
import Theorems.hex_55.hex_f1.Thm_Formalism_MainNotions_G_Joints_monomial_mem_Pol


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
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (x : MvPolynomial (Fin N × Fin k) F) :
    ∃ W : Submodule F (MvPolynomial (Fin N × Fin k) F), FiniteDimensional F W ∧ x ∈ W ∧
      ∀ a b, ∀ y ∈ W, glOpsE F LL S e a b y ∈ W := by
  refine ⟨x.support.sup fun mm => Pol F k (multideg mm), Submodule.finiteDimensional_finset_sup _ _, ?_, ?_⟩
  · have h : ∑ mm ∈ x.support, monomial mm (x.coeff mm) ∈ x.support.sup fun mm => Pol F k (multideg mm) := by
      refine Submodule.sum_mem _ fun mm hm => ?_
      have hle : Pol F k (multideg mm) ≤ x.support.sup fun mm => Pol F k (multideg mm) :=
        Finset.le_sup (f := fun mm => Pol F k (multideg mm)) hm
      exact hle (monomial_mem_Pol _ mm _ fun _ => rfl)
    rwa [support_sum_monomial_coeff] at h
  · intro a b
    have hle : (x.support.sup fun mm => Pol F k (multideg mm)) ≤
        (x.support.sup fun mm => Pol F k (multideg mm)).comap (glOpsE F LL S e a b) := by
      refine Finset.sup_le fun mm hm y hy => ?_
      have hle : Pol F k (multideg mm) ≤ x.support.sup fun mm => Pol F k (multideg mm) :=
        Finset.le_sup (f := fun mm => Pol F k (multideg mm)) hm
      exact hle (glOperatorsEmbedded_mem_multidegree LL S e _ a b y hy)
    exact fun y hy => hle hy
end Formalism.MainNotions.G.ColumnFamilies
