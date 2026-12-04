-- Prove2me | solution 1 for GlobalTheory.SatNonzero.eq_of_sum_abs_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:36:01.305672+00:00
-- url     : https://prove2.me/submissions/3e47dcc2-c170-43e7-8105-20053e6f02c6

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_3d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySatakeEqOfSameUnramifiedBaseChange
import Definitions.hex_7a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitarySatakeTransformIsLaurentPolynomial
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCoset
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_73.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNeZeroOfSameTransform
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SatNonzero
variable {m : ℕ}
namespace GlobalTheory.SatNonzero
theorem _root_.solution (κ : Fin m → ℤ) (h : ∑ i, |κ i| ≤ 1) :
    κ = 0 ∨ ∃ k, κ = Pi.single k 1 ∨ κ = -Pi.single k 1 := by
  by_cases h0 : κ = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ : ∃ k, κ k ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h0 (funext hc)
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => |κ i|) (Finset.mem_univ k)
  have hk1 : 1 ≤ |κ k| := Int.one_le_abs hk
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase k, |κ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hrest : ∑ i ∈ Finset.univ.erase k, |κ i| = 0 := by linarith
  have hz : ∀ i, i ≠ k → κ i = 0 := fun i hi => abs_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).1 hrest i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩))
  have hab : |κ k| = 1 := by linarith
  refine ⟨k, ?_⟩
  rcases (abs_eq zero_le_one).1 hab with e | e
  · left
    funext i
    by_cases hi : i = k
    · subst hi; rw [e, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi, hz i hi]
  · right
    funext i
    by_cases hi : i = k
    · subst hi; rw [e, Pi.neg_apply, Pi.single_eq_same]
    · rw [Pi.neg_apply, Pi.single_eq_of_ne hi, hz i hi, neg_zero]
end GlobalTheory.SatNonzero
