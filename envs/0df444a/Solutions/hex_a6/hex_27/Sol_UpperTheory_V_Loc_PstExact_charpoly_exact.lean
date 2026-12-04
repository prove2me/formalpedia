-- Prove2me | solution 1 for UpperTheory.V.Loc.PstExact.charpoly_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:15.049357+00:00
-- url     : https://prove2.me/submissions/471a17af-4a56-41be-9515-bcfefa3a1a4e

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_64.Thm_GlobalTheory_CuspGL_charpoly_eq_restrict_mul_mapQ
import Theorems.hex_c4.hex_5d.Thm_GlobalTheory_Pst_DpstMap_charpoly_dvd_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
namespace UpperTheory.V.Loc.PstExact
theorem _root_.solution {K M₀ M₁ M₂ : Type} [Field K] [AddCommGroup M₀] [Module K M₀] [FiniteDimensional K M₀]
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (i : M₀ →ₗ[K] M₁) (p : M₁ →ₗ[K] M₂) (hk : LinearMap.ker p ≤ LinearMap.range i) (hp : Function.Surjective p)
    (hd : finrank K M₁ = finrank K M₀ + finrank K M₂) (hpi : ∀ x, p (i x) = 0)
    (T₀ : End K M₀) (T₁ : End K M₁) (T₂ : End K M₂) (h₀ : ∀ x, i (T₀ x) = T₁ (i x)) (h₂ : ∀ x, p (T₁ x) = T₂ (p x)) :
    T₁.charpoly = T₀.charpoly * T₂.charpoly := by
  have hA : ∀ x ∈ LinearMap.ker p, T₁ x ∈ LinearMap.ker p := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [h₂, hx, map_zero]
  rw [GlobalTheory.CuspGL.charpoly_eq_restrict_mul_mapQ (LinearMap.ker p) T₁ hA]
  have h5 := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hp, finrank_top] at h5
  congr 1
  · symm
    refine eq_of_monic_of_dvd_of_natDegree_le (LinearMap.charpoly_monic _) (LinearMap.charpoly_monic _) ?_ ?_
    · refine charpoly_dvd_of_surjective (i.codRestrict (LinearMap.ker p) hpi) (fun y => ?_) _ _
        fun x => Subtype.ext (h₀ x)
      obtain ⟨x, hx⟩ := hk y.2
      exact ⟨x, Subtype.ext hx⟩
    · rw [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]; omega
  · symm
    refine eq_of_monic_of_dvd_of_natDegree_le (LinearMap.charpoly_monic _) (LinearMap.charpoly_monic _) ?_ ?_ |>.symm
    · refine charpoly_dvd_of_surjective (p.quotKerEquivOfSurjective hp).toLinearMap
        (p.quotKerEquivOfSurjective hp).surjective _ _ fun x => ?_
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact h₂ x
    · rw [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree, (p.quotKerEquivOfSurjective hp).finrank_eq]
end UpperTheory.V.Loc.PstExact
