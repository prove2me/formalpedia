-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_append_70ad06d2173e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:18:50.502103+00:00
-- url     : https://prove2.me/submissions/ce730a05-f1ce-42b0-b1de-039aae22fcba

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {K : Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
theorem _root_.solution {N r : ℕ} (d : Fin N → K → ℤ) (Y : Fin r → K → ℤ) (α : Fin N →₀ ℕ)
    (ν : Fin r →₀ ℕ) :
    monoList (Fin.append d Y) (α.mapDomain (Fin.castAdd r) + ν.mapDomain (Fin.natAdd N)) =
      monoList d α ++ monoList Y ν := by
  unfold monoList
  rw [← List.ofFn_id, List.ofFn_add, List.flatMap_append, List.ofFn_eq_map, List.ofFn_eq_map,
    List.flatMap_map, List.flatMap_map]
  congr 1
  · congr 1
    funext s
    have h1 : (Fin.castLE (Nat.le_add_right N r) s) = Fin.castAdd r s := rfl
    simp only [id, h1, Finsupp.add_apply,
      Finsupp.mapDomain_apply (Fin.castAdd_injective N r), Fin.append_left]
    rw [Finsupp.mapDomain_of_notMem_range, add_zero]
    rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp at this
    omega
  · congr 1
    funext s
    simp only [id, Finsupp.add_apply,
      Finsupp.mapDomain_apply (Fin.natAdd_injective r N), Fin.append_right]
    rw [Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp at this
    omega
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
