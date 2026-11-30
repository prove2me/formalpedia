-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_mem_invariants_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:08:49.711076+00:00
-- url     : https://prove2.me/submissions/7eb38624-00d9-4db3-9c06-7654cc1ac04a

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Theorems.hex_ce.hex_64.Thm_P2M_GroundTheory_ProfCoh_homology__zero_injective_498f39fa8891
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_62.hex_1b.Thm_GroundTheory_ProfCoh_exists_iCycles_eq_of_d_eq_zero
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d
import Theorems.hex_29.hex_3d.Thm_P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : ShortComplex (Rep.{u} k G)} [IsDiscreteRep X.X₁] [IsDiscreteRep X.X₂]
  [IsDiscreteRep X.X₃]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hX : X.ShortExact) (h1 : IsZero (cohomology X.X₁ 1))
    (x₃ : X.X₃) (hx₃ : x₃ ∈ X.X₃.ρ.invariants) :
    ∃ x₂ ∈ X.X₂.ρ.invariants, X.g.hom x₂ = x₃ := by
  have hepi : Epi (cohomologyMap X.g 0) := (cohomology_exact₃ hX 0 1 rfl).epi_f (h1.eq_of_tgt _ _)
  have hsurj : Function.Surjective (cohomologyMap X.g 0).hom :=
    (ModuleCat.epi_iff_surjective _).1 hepi
  let c₃ : locallyConstantCochains X.X₃ 0 := invariantsToCochains₀ X.X₃ ⟨x₃, hx₃⟩
  have hc₃ : ((cochainsComplex X.X₃).d 0 (0 + 1)).hom c₃ = 0 := by
    rw [cochainsComplex_d]
    have := congrArg (fun φ => ModuleCat.Hom.hom φ (⟨x₃, hx₃⟩ : X.X₃.ρ.invariants))
      (shortComplexH0 X.X₃).zero
    simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at this
    exact this
  obtain ⟨z₃, hz₃⟩ := exists_iCycles_eq_of_d_eq_zero (cochainsComplex X.X₃) 0 c₃ hc₃
  obtain ⟨h₂, hh₂⟩ := hsurj (((cochainsComplex X.X₃).homologyπ 0).hom z₃)
  obtain ⟨z₂, rfl⟩ := homologyπ_surjective (cochainsComplex X.X₂) 0 h₂
  change (HomologicalComplex.homologyMap (cochainsMap X.g) 0).hom _ = _ at hh₂
  rw [homologyMap_homologyπ_apply] at hh₂
  have hcyc := homologyπ_zero_injective (cochainsComplex X.X₃) hh₂
  have hcyc' := congrArg ((cochainsComplex X.X₃).iCycles 0).hom hcyc
  rw [iCycles_cyclesMap_apply, hz₃] at hcyc'

  have hd₂ : (dLocallyConstant X.X₂ 0).hom (((cochainsComplex X.X₂).iCycles 0).hom z₂) = 0 := by
    rw [← cochainsComplex_d]
    exact iCycles_d_apply _ 0 (0 + 1) z₂
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).1 (shortComplexH0_exact X.X₂)
    (((cochainsComplex X.X₂).iCycles 0).hom z₂) hd₂
  refine ⟨v.1, v.2, ?_⟩
  have e1 : X.g.hom ((((cochainsComplex X.X₂).iCycles 0).hom z₂ :
      locallyConstantCochains X.X₂ 0).1 Fin.elim0) = x₃ :=
    congrArg (fun c : locallyConstantCochains X.X₃ 0 => c.1 Fin.elim0) hcyc'
  have e2 : v.1 = (((cochainsComplex X.X₂).iCycles 0).hom z₂ :
      locallyConstantCochains X.X₂ 0).1 Fin.elim0 :=
    congrArg (fun c : locallyConstantCochains X.X₂ 0 => c.1 Fin.elim0) hv
  rw [e2]
  exact e1
end GroundTheory.ProfCoh
