-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.irr_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:36:20.327819+00:00
-- url     : https://prove2.me/submissions/120abf35-ad3d-4b88-996a-69bd26ec028b

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
open Formalism.IrreducibleCountingLemmas.TYPES
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution {g : ℕ} (L : LzData g) (τ σ : L.Irr 0) : τ = σ := by
  have hs : ∀ y : MonoidAlgebra ℂ (GL (Fin 0) (ZMod g)), ∃ c : ℂ, y = algebraMap ℂ _ c := by
    intro y
    refine MonoidAlgebra.induction_on (motive := fun y => ∃ c : ℂ, y = algebraMap ℂ _ c) y ?_ ?_ ?_
    · intro z
      have hz : z = 1 := Units.ext (Matrix.ext fun i _ => Fin.elim0 i)
      exact ⟨1, by rw [map_one, hz, map_one]⟩
    · intro f₁ f₂ h₁ h₂
      obtain ⟨c₁, e₁⟩ := h₁
      obtain ⟨c₂, e₂⟩ := h₂
      exact ⟨c₁ + c₂, by rw [e₁, e₂, map_add]⟩
    · intro r f₁ h₁
      obtain ⟨c₁, e₁⟩ := h₁
      exact ⟨r * c₁, by rw [e₁, map_mul, Algebra.smul_def]⟩
  have key : ∀ x : L.Irr 0, L.idem x = 1 := by
    intro x
    obtain ⟨c, hc⟩ := hs (L.idem x)
    have h1 := L.idem_idem x
    have h2 := L.idem_ne x
    rw [hc, ← map_mul] at h1
    have h3 : c * c = c := (algebraMap ℂ (MonoidAlgebra ℂ (GL (Fin 0) (ZMod g)))).injective h1
    have h4 : c ≠ 0 := by
      rintro rfl
      exact h2 (by rw [hc, map_zero])
    have h5 : c = 1 := mul_left_cancel₀ h4 (h3.trans (mul_one c).symm)
    rw [hc, h5, map_one]
  by_contra hne
  have h6 := L.idem_orth τ σ hne
  rw [key τ, key σ, one_mul] at h6
  exact one_ne_zero h6
end Formalism.MainNotions.PairedCharacterCondition.RT
