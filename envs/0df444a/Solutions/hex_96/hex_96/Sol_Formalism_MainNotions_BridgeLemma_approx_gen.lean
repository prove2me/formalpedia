-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.approx_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:54:51.502791+00:00
-- url     : https://prove2.me/submissions/21f5e789-e44a-429a-af23-5ed82e0bd1e4

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_44.hex_64.Thm_Formalism_MainNotions_BridgeLemma_int_of_forall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (p : HeightOneSpectrum (𝓞 F)) (U : ∀ p, AddSubgroup (A p).Ep) (hU : ∀ p, IsOpen (U p : Set (A p).Ep))
    (hle : ∀ p, (U p : Set (A p).Ep) ⊆ (A p).O)
    (hfin : {p | (U p : Set (A p).Ep) ≠ ((A p).O : Set (A p).Ep)}.Finite) (y : (A p).Ep) (hy : y ∈ (A p).O) :
    ∃ z : 𝓞 E, (A p).ιE (z : E) - y ∈ U p ∧ ∀ p', p' ≠ p → (A p').ιE (z : E) ∈ U p' := by
  obtain ⟨t, ht⟩ := H.sa U hU hfin (Function.update (fun _ => 0) p y) (by
    refine (Set.finite_singleton p).subset ?_
    intro p' hp'
    by_contra hne
    apply hp'
    rw [Function.update_of_ne hne]
    exact (A p').O.zero_mem)
  have h1 : (A p).ιE t - y ∈ U p := by
    have := ht p
    rwa [Function.update_self] at this
  have h2 : ∀ p', p' ≠ p → (A p').ιE t ∈ U p' := by
    intro p' hne
    have := ht p'
    rwa [Function.update_of_ne hne, sub_zero] at this
  obtain ⟨z, hz⟩ := int_of_forall H t (by
    intro p'
    by_cases hne : p' = p
    · subst hne
      have := (A p').O.add_mem (hle p' h1) hy
      rwa [sub_add_cancel] at this
    · exact hle p' (h2 p' hne))
  exact ⟨z, by rw [hz]; exact h1, fun p' hne => by rw [hz]; exact h2 p' hne⟩
end Formalism.MainNotions.BridgeLemma
