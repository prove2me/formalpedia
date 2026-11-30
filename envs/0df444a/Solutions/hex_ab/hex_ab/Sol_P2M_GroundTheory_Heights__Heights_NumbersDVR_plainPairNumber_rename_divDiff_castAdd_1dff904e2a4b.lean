-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_castAdd_1dff904e2a4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:14:44.994325+00:00
-- url     : https://prove2.me/submissions/53f6c9a8-d0e5-43fe-a7ab-640d252cd8ec

import Mathlib
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6
import Theorems.hex_4b.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_tailMono_castAdd_8d78cdd6d587
import Theorems.hex_ae.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_tailMono_natAdd_46ab357f0e8e
import Theorems.hex_f9.hex_41.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_term_tail_55c7e265dc52
import Theorems.hex_40.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_prod_X_natAdd_91b86ea241b4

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
namespace GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
theorem _root_.solution {N r : ℕ} (i : Fin N) (G : MvPolynomial (Fin N) ℤ) :
    rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff (Fin.castAdd r i)
        (rename (Fin.castAdd r) G * rename (Fin.natAdd N) (∏ j : Fin r, X j))) =
      rename (Sum.map (Fin.castAdd r) (Fin.castAdd r))
          (rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff i G)) *
        ∏ j : Fin r, X (Sum.inl (Fin.natAdd N j)) := by
  classical
  have hinj : Function.Injective
      (fun μ : Fin N →₀ ℕ => Finsupp.mapDomain (Fin.castAdd r) μ + tailMono N r) :=
    fun a b h => Finsupp.mapDomain_injective (Fin.castAdd_injective _ _) (add_right_cancel h)
  have hsub : (rename (Fin.castAdd r) G * monomial (tailMono N r) 1).support ⊆
      G.support.image (fun μ => Finsupp.mapDomain (Fin.castAdd r) μ + tailMono N r) := by
    intro ν hν
    rw [mem_support_iff, coeff_mul_monomial'] at hν
    split_ifs at hν with hle
    · rw [mul_one] at hν
      have hmem : ν - tailMono N r ∈ (rename (Fin.castAdd r) G).support := mem_support_iff.mpr hν
      rw [support_rename_of_injective (Fin.castAdd_injective _ _), Finset.mem_image] at hmem
      obtain ⟨μ, hμ, he⟩ := hmem
      exact Finset.mem_image.mpr ⟨μ, hμ, by rw [he, tsub_add_cancel_of_le hle]⟩
    · exact absurd rfl hν
  rw [prod_X_natAdd, rename_divDiff_eq_sum (Fin.castAdd r i) _ hsub,
    Finset.sum_image fun a _ b _ h => hinj h, rename_divDiff_eq_sum i G subset_rfl, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hc : ∀ j, (Finsupp.mapDomain (Fin.castAdd r) μ + tailMono N r) (Fin.castAdd r j) = μ j := by
    intro j
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castAdd_injective _ _), tailMono_castAdd,
      add_zero]
  have hn : ∀ j, (Finsupp.mapDomain (Fin.castAdd r) μ + tailMono N r) (Fin.natAdd N j) = 1 := by
    intro j
    have hj : Fin.natAdd N j ∉ Set.range (Fin.castAdd r : Fin N → Fin (N + r)) := by
      rintro ⟨k, hk⟩
      have := congrArg Fin.val hk
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hj, tailMono_natAdd, zero_add]
  rw [coeff_mul_monomial, coeff_rename_mapDomain _ (Fin.castAdd_injective _ _), mul_one,
    term_tail i μ _ hc hn, map_mul, rename_C, mul_assoc]
end GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
