-- Prove2me | solution 1 for GlobalTheory.FrobDescent.eq_pow_mul_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:38:13.908771+00:00
-- url     : https://prove2.me/submissions/e3ef5349-d66a-44fd-9bb2-3916258cf83c

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.TorsionBoundCompare PowerSeries
variable {O E A R : Type} [CommRing O] [CommRing E] [CommRing A] [CommRing R] {n p : ℕ}
namespace GlobalTheory.FrobDescent
theorem _root_.solution (f : LetA O n) (m : ℕ) (h : ∀ i, ∀ j < m, (p : O) ∣ coeff j (f i)) :
    ∃ b b' : LetA O n, f = letπ ^ m * b + (p : LetA O n) * b' := by
  have h' : ∀ i j, ∃ d, j < m → coeff j (f i) = (p : O) * d := fun i j => by
    by_cases hj : j < m
    · obtain ⟨d, hd⟩ := h i j hj
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose d hd using h'
  have h2 : ∀ i, (X : O⟦X⟧) ^ m ∣ f i - (p : O⟦X⟧) * mk (d i) := fun i => by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [map_sub, hd i j hj, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, coeff_mk, sub_self]
  choose b hb using h2
  exact ⟨b, fun i => mk (d i), funext fun i => eq_add_of_sub_eq (hb i)⟩
end GlobalTheory.FrobDescent
