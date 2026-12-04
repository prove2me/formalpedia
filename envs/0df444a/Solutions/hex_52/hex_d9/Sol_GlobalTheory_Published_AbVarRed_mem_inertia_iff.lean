-- Prove2me | solution 1 for GlobalTheory.Published.AbVarRed.mem_inertia_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:34.626841+00:00
-- url     : https://prove2.me/submissions/3752738f-bea9-45dc-a0f4-94afaf52f76d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open AbVarRed IsLocalRing
open GlobalTheory.Published.AbVarRed
namespace GlobalTheory.Published.AbVarRed
theorem _root_.solution {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (V : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) :
    σ ∈ inertia K V ↔ σ • V = V ∧ ∀ x ∈ V, V.valuation (σ x - x) < 1 := by
  have key : ∀ τ : V.decompositionSubgroup K, τ ∈ V.inertiaSubgroup K ↔
      ∀ x ∈ V, V.valuation ((τ : Ω ≃ₐ[K] Ω) x - x) < 1 := fun τ => by
    have h : ∀ x : V, τ • residue V x = residue V x ↔ V.valuation ((τ : Ω ≃ₐ[K] Ω) x - x) < 1 := fun x => by
      rw [← ResidueField.residue_smul, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff]
      rfl
    rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
    constructor
    · intro e x hx
      exact (h ⟨x, hx⟩).1 (DFunLike.congr_fun e (residue V ⟨x, hx⟩))
    · intro e
      refine RingEquiv.ext fun y => ?_
      obtain ⟨x, rfl⟩ := residue_surjective y
      exact (h x).2 (e x x.2)
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.2, (key τ).1 hτ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨σ, h1⟩, (key _).2 h2, rfl⟩
end GlobalTheory.Published.AbVarRed
