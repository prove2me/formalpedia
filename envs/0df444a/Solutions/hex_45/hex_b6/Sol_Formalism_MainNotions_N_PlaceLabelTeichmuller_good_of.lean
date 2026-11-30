-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.good_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:51:21.666378+00:00
-- url     : https://prove2.me/submissions/a6b881d2-fe7b-44dd-8fb7-e3609e56ea60

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_3f.hex_fe.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_pp_eq
import Theorems.hex_e2.hex_91.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_mem_rootSet_iff
import Theorems.hex_e6.hex_8e.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_root_finOrd
import Theorems.hex_a4.hex_f1.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_BB_iff
import Theorems.hex_eb.hex_c2.Thm_Formalism_MainNotions_AdmissibleThreePrime_isOfFinOrder_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable {g : ℕ} [Fact g.Prime]
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution {PP J : Type} (N : ℕ) (f : PP → (ZMod g)[X]) (χ : PP → J → (ZMod g)ˣ)
    (h : Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.GoodAt (ZMod g) (Formalism.CyclotomicNorms.Fbar g) N f χ) :
    Formalism.CyclotomicNorms.IsGood N g f χ ∧ Formalism.CyclotomicNorms.IsGood N g f (fun v j => (χ v j)⁻¹) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  have hfo : ∀ v, ∀ x ∈ Formalism.CyclotomicNorms.rootsBar (f v), IsOfFinOrder x := fun v x hx =>
    root_finOrd (a0 v).2.2 (a0 v).2.1 hx
  have c2 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ Formalism.CyclotomicNorms.BB N g → ∀ v, ∀ x ∈ Formalism.CyclotomicNorms.rootsBar (f v),
      ∀ y ∈ Formalism.CyclotomicNorms.rootsBar (f v), Formalism.CyclotomicNorms.primeToPart ℓ x = Formalism.CyclotomicNorms.primeToPart ℓ y → x = y := by
    intro l hl hBB v x hx y hy hxy
    rw [pp_eq l hl x (hfo v x hx), pp_eq l hl y (hfo v y hy)] at hxy
    refine a2 l hl ?_ v ((mem_rootSet_iff _ _).mpr hx) ((mem_rootSet_iff _ _).mpr hy) hxy
    rw [ZMod.card]
    exact fun h => hBB ((BB_iff N l).mpr h)
  have c3 := fun (l : ℕ) (hl : l.Prime) (hne : l ≠ g) v j x (hx : x ∈ Formalism.CyclotomicNorms.rootsBar (f v)) =>
    a3 l hl (by rw [ZMod.card]; exact hne) v j x ((mem_rootSet_iff _ _).mpr hx)
  refine ⟨⟨a0, a1, c2, ?_, a4, a5⟩, ⟨a0, a1, c2, ?_, a4, a5⟩⟩
  · intro l hl hne v j x hx
    rw [pp_eq l hl x (hfo v x hx), pp_eq l hl _ (Formalism.MainNotions.AdmissibleThreePrime.isOfFinOrder_alg (χ v j))]
    exact (c3 l hl hne v j x hx).1
  · intro l hl hne v j x hx
    rw [pp_eq l hl x (hfo v x hx), pp_eq l hl _ (Formalism.MainNotions.AdmissibleThreePrime.isOfFinOrder_alg (χ v j)⁻¹)]
    exact (c3 l hl hne v j x hx).2
end Formalism.MainNotions.N.PlaceLabelTeichmuller
