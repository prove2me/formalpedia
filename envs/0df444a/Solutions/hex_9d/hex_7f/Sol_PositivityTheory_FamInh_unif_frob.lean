-- Prove2me | solution 1 for PositivityTheory.FamInh.unif_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:21.917674+00:00
-- url     : https://prove2.me/submissions/dffbd5ca-0808-4d10-8f37-31ae6201d513

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_b1.hex_77.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinA
import Definitions.hex_30.hex_f5.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinKer
import Definitions.hex_ab.hex_85.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_IsOpenQuotientMapArt0
import Theorems.hex_87.hex_b7.Thm_PositivityTheory_FamInh_res_toAb
import Theorems.hex_f5.hex_81.Thm_PositivityTheory_FamInh_res_art0
import Theorems.hex_9d.hex_53.Thm_PositivityTheory_FamInh_mem_of_forall_res
import Theorems.hex_25.hex_db.Thm_PositivityTheory_FamInh_isClosed_map_toAb
import Theorems.hex_cd.hex_60.Thm_PositivityTheory_FamInh_isAlgClosure_top
import Theorems.hex_dd.hex_c0.Thm_PositivityTheory_FamInh_ine_le_ker_iff
import Theorems.hex_ed.hex_84.Thm_GroundTheory_Global_localSymbol_eq_arithFrobAt
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_b3.hex_ea.Thm_PositivityTheory_FamInh_exists_place_between
import Theorems.hex_0d.hex_66.Thm_PositivityTheory_FamInh_inertia_eq_bot_iff
import Theorems.hex_65.hex_e6.Thm_PositivityTheory_FamInh_res_isArithFrobAt
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_Gal_isClosed_Ine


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
open PositivityTheory PositivityTheory.FamInh
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {E Ω}
variable {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
namespace PositivityTheory.FamInh
theorem _root_.solution (hA : IsPlaceOver A v) {π : (v.adicCompletion E)ˣ} (hπ : ord (π : v.adicCompletion E) = 1)
    {σ : G E Ω} (hσ : IsFrob (F := E) A (normV v) σ) :
    (toAb E Ω σ)⁻¹ * art0 E Ω (localIdele E v π) ∈ (Ine (F := E) A).map (toAb E Ω) := by
  refine mem_of_forall_res (isClosed_map_toAb (isClosed_Ine A)) fun L _ _ hL => ?_
  have := isAlgClosure_top L
  obtain ⟨w, hw, hwv⟩ := exists_place_between (L := L) hA
  rw [ine_le_ker_iff L hw] at hL
  rw [map_mul, map_inv, res_toAb, res_art0, localSymbol_eq_arithFrobAt v w ((inertia_eq_bot_iff v w).1 hL) hπ]
  have h := (res_isArithFrobAt hw hσ).mul_inv_mem_inertia
    (IsArithFrobAt.arithFrobAt (𝓞 E) (L ≃ₐ[E] L) w.asIdeal)
  rw [hL, Subgroup.mem_bot, mul_inv_eq_one] at h
  rw [h, inv_mul_cancel]
end PositivityTheory.FamInh
