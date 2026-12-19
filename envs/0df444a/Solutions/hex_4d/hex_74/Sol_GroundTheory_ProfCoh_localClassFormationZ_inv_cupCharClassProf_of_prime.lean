-- Prove2me | solution 1 for GroundTheory.ProfCoh.localClassFormationZ_inv_cupCharClassProf_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T07:11:19.215705+00:00
-- url     : https://prove2.me/submissions/6f752ecf-eba3-4b42-b84d-5ea7b018e697

import Theorems.hex_e0.hex_71.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
import Theorems.hex_e6.hex_24.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c
import Theorems.hex_37.hex_89.Thm_GroundTheory_ProfCoh_exists_cocycle_cupCharClassProf
import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime
import Theorems.hex_7c.hex_b9.Thm_GroundTheory_ProfCoh_ord_eq_of_eq
import Theorems.hex_e8.hex_66.Thm_GroundTheory_ProfCoh_unramifiedDegree_eq_of_eq
import Theorems.hex_6f.hex_73.Thm_GroundTheory_ProfCoh_galFixedFieldEquivOpen_symm_apply
import Theorems.hex_25.hex_91.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_relDeg_eq_iff
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_7a.hex_19.Thm_GroundTheory_LocalField_relDeg_fixingOpenSubgroup
import Theorems.hex_8e.hex_e7.Thm_GroundTheory_LocalField_valuation_fixingOpenSubgroup
import Theorems.hex_5f.hex_06.Thm_GroundTheory_ProfCoh_brauerInvZ_cohomologyULiftIntAddEquiv
import Theorems.hex_63.hex_64.Thm_GroundTheory_ProfCoh_brauerInvZ_galCupClass_of_unramified
import Theorems.hex_9d.hex_c0.Thm_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomologyMapAlong
import Theorems.hex_8b.hex_01.Thm_GroundTheory_ProfCoh_localClassFormationZ_inv
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.CupSymbolPrime
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
section Comp

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

@[simp]
private theorem contCharComp_apply (χ : Additive G →ₜ+ QZ) (φ : H →* G) (hφ : Continuous φ) (x : H) :
    contCharComp χ φ hφ (Additive.ofMul x) = χ (Additive.ofMul (φ x)) :=
  rfl


end Comp
section Naturality

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

private theorem cohomologyMapAlong_cupCharClassProf (φ : H →* G) (hφ : Continuous φ) {A : Rep ℤ G}
    {B : Rep ℤ H} [IsDiscreteRep A] [IsDiscreteRep B] (f : Rep.res φ A ⟶ B) (χ : Additive G →ₜ+ QZ)
    (a : A.ρ.invariants) (b : B.ρ.invariants) (hab : (b : B) = f.hom (a : A)) :
    (cohomologyMapAlong φ hφ f 2).hom ((cupCharClassProf A χ).hom a) =
      (cupCharClassProf B (contCharComp χ φ hφ)).hom b := by
  obtain ⟨w, hw, hwc⟩ := GroundTheory.ProfCoh.exists_cocycle_cupCharClassProf A χ a
  obtain ⟨w', hw', hwc'⟩ := GroundTheory.ProfCoh.exists_cocycle_cupCharClassProf B (contCharComp χ φ hφ) b
  rw [← hw, ← hw', P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa]
  congr 1
  apply cocycleι_injective
  apply cochainOf_injective
  rw [P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c]
  funext v
  rw [hwc', hwc, hab]
  exact map_zsmul f.hom.toAddMonoidHom _ _


end Naturality

end GroundTheory.ProfCoh
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (E : IntermediateField K Ω)
    [FiniteDimensional K E] (χ : Additive Gal(Ω/K) →ₜ+ QZ)
    (π : Abstract.fixedModule Ωˣ ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)))
    (hπ : (localClassFieldData K Ω).valuation (fixingOpenSubgroup E) π = Multiplicative.ofAdd 1)
    (σ : ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)))
    (hσ : (localClassFieldData K Ω).relDeg (fixingOpenSubgroup E) σ = Multiplicative.ofAdd 1)
    (hχ : ∀ g ∈ ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)) ⊓
      (localClassFieldData K Ω).deg.ker, χ (Additive.ofMul g) = 0) :
    (localClassFormationZ K Ω).inv (fixingOpenSubgroup E)
      ((cupCharClassProf (Rep.res ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) :
          Subgroup Gal(Ω/K)).subtype (galUnitsZ K Ω))
        (contCharComp χ _ (continuous_subgroup_subtype _))).hom
          (fixedToInvariants _ π)) = χ (Additive.ofMul (σ : Gal(Ω/K))) := by
  have hSig : fixedField ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)) = E := by
    rw [coe_fixingOpenSubgroup]
    exact InfiniteGalois.fixedField_fixingSubgroup E
  have hπmem : ((π : Ωˣ) : Ω) ∈
      fixedField ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)) :=
    (mem_fixedField_iff _ _).2 fun g hg => (mem_fixedModule_units_iff' _ _).1 π.2 g hg
  let π' : (fixedField ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)))ˣ :=
    Units.mk0 ⟨_, hπmem⟩ (fun h => (π : Ωˣ).ne_zero (congrArg Subtype.val h))
  let χS : Additive Gal(Ω/fixedField ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) :
      Subgroup Gal(Ω/K))) →ₜ+ QZ :=
    contCharComp χ (AlgEquiv.restrictScalarsHom K) (continuous_restrictScalarsHom_of_tower _ _ _)
  let σ' := (galFixedFieldEquivOpen (fixingOpenSubgroup E)).symm σ

  have hcup : (cohomologyMapAlong (galFixedFieldEquivOpen (fixingOpenSubgroup E)).toMonoidHom
      (continuous_galFixedFieldEquivOpen _) (galUnitsZOpenHom (fixingOpenSubgroup E)) 2).hom
      ((cupCharClassProf (Rep.res ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) :
          Subgroup Gal(Ω/K)).subtype (galUnitsZ K Ω))
        (contCharComp χ _ (continuous_subgroup_subtype _))).hom (fixedToInvariants _ π)) =
      galCupClass _ Ω χS π' := by
    have hab : ((unitsInvariant _ Ω π' : (galUnitsZ _ Ω).ρ.invariants) : galUnitsZ _ Ω) =
        (galUnitsZOpenHom (fixingOpenSubgroup E)).hom (fixedToInvariants _ π : _) := by
      apply Additive.toMul.injective
      apply Units.ext
      rfl
    rw [cohomologyMapAlong_cupCharClassProf _ _ _ _ _ (unitsInvariant _ Ω π') hab]
    rfl
  have e := cohomologyULiftIntAddEquiv_cohomologyMapAlong
    (Rep.res ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)).subtype
      (galUnits.{0} K Ω))
    (galFixedFieldEquivOpen (fixingOpenSubgroup E)).toMonoidHom (continuous_galFixedFieldEquivOpen _)
    (galUnitsOpenHom (fixingOpenSubgroup E)) (galUnitsZOpenHom (fixingOpenSubgroup E))
    (fun _ => rfl) 2
  rw [localClassFormationZ_inv, localInv_apply, openCohomologyIso_hom,
    ← brauerInvZ_cohomologyULiftIntAddEquiv]
  refine (congrArg (brauerInvZ _ Ω) ((e _).trans ((congrArg _ (AddEquiv.apply_symm_apply _ _)).trans
    hcup))).trans ?_

  have hord : ord ((π' : fixedField ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) :
      Subgroup Gal(Ω/K)))) = 1 := by
    have h := valuation_fixingOpenSubgroup E π
    rw [hπ] at h
    have h' : ((ord ((unitsEquivFixingOpen K E π : Eˣ) : E) : ℤ) : ℤ̂) = ((1 : ℤ) : ℤ̂) := by
      rw [Int.cast_one]
      exact (Multiplicative.ofAdd.injective h).symm
    rw [← Int.cast_injective h']
    exact ord_eq_of_eq hSig _ _ _
  have hσ' : unramifiedDegree _ Ω σ' = Multiplicative.ofAdd 1 := by
    rw [← hσ, relDeg_fixingOpenSubgroup E σ]
    exact unramifiedDegree_eq_of_eq hSig _ _ (fun y => galFixedFieldEquivOpen_symm_apply _ σ y)
  have hψ : ∀ g ∈ (unramifiedDegree (fixedField ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) :
      Subgroup Gal(Ω/K))) Ω).ker, χS (Additive.ofMul g) = 0 := by
    intro g hg
    set g₀ := galFixedFieldEquivOpen (fixingOpenSubgroup E) g
    have h1 : (localClassFieldData K Ω).relDeg (fixingOpenSubgroup E) g₀ = 1 := by
      rw [relDeg_fixingOpenSubgroup E g₀]
      refine (unramifiedDegree_eq_of_eq hSig.symm _ g (fun y => rfl)).trans hg
    rw [ClassFieldData.relDeg_eq_iff, one_pow] at h1
    exact hχ (g₀ : Gal(Ω/K)) ⟨g₀.2, h1⟩
  rw [brauerInvZ_galCupClass_of_unramified χS hψ hσ' π', hord, one_smul]
  change χ (Additive.ofMul (AlgEquiv.restrictScalarsHom K σ')) = _
  congr 2
  exact AlgEquiv.ext fun y => galFixedFieldEquivOpen_symm_apply _ σ y
end GroundTheory.ProfCoh
