-- Prove2me | solution 1 for Formalism.ExponentWindows.mem_span_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:59:40.573734+00:00
-- url     : https://prove2.me/submissions/b30c5457-a93d-4e65-820e-28db07f793fe

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_a0.hex_30.Thm_Formalism_ExponentWindows_coprimeRat_pow_pow
import Theorems.hex_aa.hex_51.Thm_Formalism_ExponentWindows_coprimeRat_prod_left
import Theorems.hex_a8.hex_d8.Thm_Formalism_ExponentWindows_mem_of_mul_mem_coprime
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {ℓ ell : ℕ} {p : ℕ → PowerSeries O}
    (hP : DistinguishedFamily ϖ ℓ ell p) (E : ℕ → ℕ) (f : PowerSeries O) (S : Finset ℕ) :
    S ⊆ Finset.range ell → (∀ s ∈ S, f ∈ Ideal.span {p s ^ E s}) →
      f ∈ Ideal.span {∏ s ∈ S, p s ^ E s} := by
  induction S using Finset.induction_on with
  | empty => intro _ _; simp
  | insert t S ht ih =>
    intro hS hf
    have hS' : S ⊆ Finset.range ell := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ht' : t < ell := Finset.mem_range.mp (hS (Finset.mem_insert_self t S))
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp
      (ih hS' (fun s hs => hf s (Finset.mem_insert_of_mem hs)))
    have hc : CoprimeRat ϖ (∏ s ∈ S, p s ^ E s) (p t ^ E t) := by
      refine coprimeRat_prod_left S _ (fun s hs => ?_)
      have hs' : s < ell := Finset.mem_range.mp (hS' hs)
      have hne : s ≠ t := fun e => ht (e ▸ hs)
      exact coprimeRat_pow_pow (hP.2 s hs' t ht' hne) _ _
    have hw := mem_of_mul_mem_coprime hϖ (hP.1 t ht') (E t) hc (hf t (Finset.mem_insert_self t S))
    obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    rw [Finset.prod_insert ht]
    exact Ideal.mem_span_singleton'.mpr ⟨m, by ring⟩
end Formalism.ExponentWindows
