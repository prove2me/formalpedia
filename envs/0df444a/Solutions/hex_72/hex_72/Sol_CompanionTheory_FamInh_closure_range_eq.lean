-- Prove2me | solution 1 for CompanionTheory.FamInh.closure_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:41.167057+00:00
-- url     : https://prove2.me/submissions/4357099c-7e83-4801-8322-8cea8683c7a6

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_9c.hex_87.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_ArtinA
import Definitions.hex_43.hex_4a.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_ArtinKer
import Definitions.hex_a5.hex_20.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_IsOpenQuotientMapArt0
import Theorems.hex_70.hex_e5.Thm_CompanionTheory_FamInh_res_toAb
import Theorems.hex_be.hex_cc.Thm_CompanionTheory_FamInh_continuous_res
import Theorems.hex_6f.hex_cf.Thm_CompanionTheory_FamInh_res_art0
import Theorems.hex_8c.hex_be.Thm_CompanionTheory_FamInh_eq_of_forall_res
import Theorems.hex_26.hex_ad.Thm_CompanionTheory_FamInh_isClosed_map_toAb
import Theorems.hex_dc.hex_09.Thm_CompanionTheory_FamInh_isAlgClosure_top
import Theorems.hex_16.hex_1a.Thm_CompanionTheory_FamInh_exists_lift_dec
import Theorems.hex_b1.hex_fe.Thm_CompanionTheory_FamInh_exists_place_between
import Theorems.hex_88.hex_a5.Thm_CompanionTheory_FamInh_res_mem_stabilizer
import Theorems.hex_c3.hex_ce.Thm_GroundTheory_Global_exists_localSymbol_eq
import Theorems.hex_2d.hex_c3.Thm_GroundTheory_Global_localSymbol_mem_stabilizer
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 Formalism.L2.Host GlobalTheory.HeckeGal
open GroundTheory.LocalField GroundTheory.Global GroundTheory.Global.SemiLocal
open CompanionTheory CompanionTheory.FamInh
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {E Ω}
variable {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
namespace CompanionTheory.FamInh
theorem _root_.solution (hA : IsPlaceOver A v) :
    ((art0 E Ω).comp (localIdele E v)).range.topologicalClosure = (Dec (F := E) A).map (toAb E Ω) := by
  refine eq_of_forall_res (Subgroup.isClosed_topologicalClosure _) (isClosed_map_toAb (isClosed_Dec A))
    fun L _ _ => ?_
  have := isAlgClosure_top L
  obtain ⟨w, hw, hwv⟩ := exists_place_between (L := L) hA
  constructor
  · rintro h _ ⟨σ, hσ, rfl⟩
    obtain ⟨x, hx⟩ := exists_localSymbol_eq (v := v) ⟨w, hwv⟩ (res_mem_stabilizer hw hσ)
    rw [MonoidHom.mem_ker, res_toAb, ← hx, ← res_art0]
    exact h (Subgroup.le_topologicalClosure _ ⟨x, rfl⟩)
  · intro h
    have : T2Space (L ≃ₐ[E] L) := krullTopology_t2
    refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_singleton.preimage (continuous_res L))
    rintro _ ⟨x, rfl⟩
    obtain ⟨σ, hσ, e⟩ := exists_lift_dec hw (localSymbol_mem_stabilizer L v ⟨w, hwv⟩ x)
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, res_art0, ← e, ← res_toAb]
    exact h ⟨σ, hσ, rfl⟩
end CompanionTheory.FamInh
