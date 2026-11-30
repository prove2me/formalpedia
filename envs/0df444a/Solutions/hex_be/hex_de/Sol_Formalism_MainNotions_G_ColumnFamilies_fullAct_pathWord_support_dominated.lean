-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.fullAct_pathWord_support_dominated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:04:13.284266+00:00
-- url     : https://prove2.me/submissions/4552cff8-bc88-482d-9c54-2a20c640afcc

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_02.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsDominantTopWeightNonzero
import Theorems.hex_f5.hex_e2.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_factEV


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
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {L : Type} [CommRing L] {n : ℕ}
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (isVec : ℕ → Bool) (B : ℕ → ℕ) (μ : ℕ → Fin n → ℤ) (i : ℕ) (I' : ℤ → Finset (Fin n))
    (g : (Matrix (Fin n) (Fin n) L)ˣ) (hp : IsPath n isVec B μ i) (hI : IsIndex (μ i) I') :
    ∀ e ∈ (actAll isVec (↑g : Matrix (Fin n) (Fin n) L) (↑g⁻¹ : Matrix (Fin n) (Fin n) L)
        (psiPath L isVec μ i I')).support, DomLe (Finsupp.weight (torusW isVec) e) (μ i) := by
  intro e he
  refine (Top.factEV L n i isVec B μ I' g hp hI).1 _ ?_
  intro h0
  have h1 := congrArg (coeff e) h0
  rw [coeff_weightedHomogeneousComponent, if_pos rfl, coeff_zero] at h1
  exact (mem_support_iff.1 he) h1
end Formalism.MainNotions.G.ColumnFamilies
