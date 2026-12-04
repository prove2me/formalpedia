-- Prove2me | solution 1 for GroundTheory.ProfCoh.finite_cohomology_one_rootsOfUnity_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:42:48.39175+00:00
-- url     : https://prove2.me/submissions/b507c722-3a0c-4f87-8bf4-1e86842d3c40

import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
import Theorems.hex_56.hex_10.Thm_GroundTheory_ProfCoh_kummerSequenceRes_shortExact
import Theorems.hex_4b.hex_3e.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_one_galUnits_open
import Theorems.hex_69.hex_ea.Thm_GroundTheory_LocalField_finite_quotient_range_pow
import Theorems.hex_4b.hex_79.Thm_GroundTheory_LocalField_mem_invariants
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ} (hn : (n : K) ≠ 0)
  (V : OpenSubgroup Gal(Ksep/K))
include hn
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    Finite (cohomology (Rep.res (V : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep n)) 1) := by
  let := GroundTheory.LocalField.algebraicValuativeRel K Ksep
  let := GroundTheory.LocalField.algebraicTopology K Ksep
  have := GroundTheory.LocalField.algebraicTopology_isValuativeTopology K Ksep
  have := GroundTheory.LocalField.algebraicValuativeRel_valuativeExtension K Ksep
  let E := IntermediateField.fixedField (V : Subgroup Gal(Ksep/K))
  let S := kummerSequenceRes (K := K) (Ksep := Ksep) n (V : Subgroup Gal(Ksep/K))
  have hS : S.ShortExact := kummerSequenceRes_shortExact n _ hn
  have h1 : Subsingleton (cohomology S.X₂ 1) := subsingleton_cohomology_one_galUnits_open K Ksep V
  have hfix : ∀ (u : Eˣ) (σ : (V : Subgroup Gal(Ksep/K))),
      S.X₃.ρ σ (Additive.ofMul (Units.map (algebraMap E Ksep : E →* Ksep) u)) =
        Additive.ofMul (Units.map (algebraMap E Ksep : E →* Ksep) u) := fun u σ =>
    congrArg Additive.ofMul (Units.ext ((IntermediateField.mem_fixedField_iff _ _).1 (u : E).2 σ σ.2))
  let φ : Additive Eˣ →+ S.X₃.ρ.invariants :=
    { toFun := fun u => ⟨Additive.ofMul (Units.map (algebraMap E Ksep : E →* Ksep) u.toMul),
        (Representation.mem_invariants _ _).2 (hfix u.toMul)⟩
      map_zero' := Subtype.ext (by
        change Additive.ofMul (Units.map (algebraMap E Ksep : E →* Ksep) 1) = Additive.ofMul (1 : Ksepˣ)
        rw [map_one])
      map_add' := fun a b => Subtype.ext (by
        change Additive.ofMul (Units.map (algebraMap E Ksep : E →* Ksep) (a.toMul * b.toMul)) =
          Additive.ofMul (Units.map (algebraMap E Ksep : E →* Ksep) a.toMul *
            Units.map (algebraMap E Ksep : E →* Ksep) b.toMul)
        rw [map_mul]) }
  let ψ : Additive Eˣ →+ cohomology S.X₁ 1 :=
    (δ hS 0 1 rfl).hom.toAddMonoidHom.comp ((H0Iso S.X₃).inv.hom.toAddMonoidHom.comp φ)
  have hsurj : Function.Surjective ψ := fun x => by
    obtain ⟨v, hv⟩ := exists_δ_H0Iso_inv_eq hS h1 x
    have ha : ((Additive.toMul (v : S.X₃) : Ksepˣ) : Ksep) ∈ E :=
      (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ =>
        congrArg (fun y : Additive Ksepˣ => ((Additive.toMul y : Ksepˣ) : Ksep))
          ((Representation.mem_invariants _ _).1 v.2 ⟨σ, hσ⟩)
    let u : Eˣ := Units.mk0 ⟨_, ha⟩ fun h => (Additive.toMul (v : S.X₃) : Ksepˣ).ne_zero
      (congrArg Subtype.val h)
    have hu : φ (Additive.ofMul u) = v := Subtype.ext (congrArg Additive.ofMul (Units.ext rfl))
    refine ⟨Additive.ofMul u, ?_⟩
    change (δ hS 0 1 rfl).hom ((H0Iso S.X₃).inv.hom (φ (Additive.ofMul u))) = x
    rw [hu, hv]
  have hker : ∀ u : Additive Eˣ, ψ (n • u) = 0 := fun u => by
    change (δ hS 0 1 rfl).hom ((H0Iso S.X₃).inv.hom (φ (n • u))) = 0
    rw [map_nsmul]
    refine (δ_H0Iso_inv_eq_zero_iff hS (n • φ u)).2 ⟨φ u, Subtype.ext ?_⟩
    exact nsmul_id_hom_apply (galUnits.{0} K Ksep) n _
  have hmE : ((n : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap K E) n]
    exact (map_ne_zero_iff _ (algebraMap K E).injective).2 hn
  have hfinE : Finite (Eˣ ⧸ (powMonoidHom n : Eˣ →* Eˣ).range) :=
    GroundTheory.LocalField.finite_quotient_range_pow (K := E) hmE
  let ψm : Eˣ →* Multiplicative (cohomology S.X₁ 1) := AddMonoidHom.toMultiplicativeRight ψ
  have hle : (powMonoidHom n : Eˣ →* Eˣ).range ≤ ψm.ker := by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (ψ (Additive.ofMul (u ^ n))) = 1
    rw [ofMul_pow, hker]
    rfl
  refine Finite.of_surjective (fun q => Multiplicative.toAdd (QuotientGroup.lift _ ψm hle q)) fun x => ?_
  obtain ⟨u, rfl⟩ := hsurj x
  refine ⟨QuotientGroup.mk (Additive.toMul u), ?_⟩
  change Multiplicative.toAdd (QuotientGroup.lift _ ψm hle (QuotientGroup.mk (Additive.toMul u))) = ψ u
  rw [QuotientGroup.lift_mk]
  rfl
end GroundTheory.ProfCoh
