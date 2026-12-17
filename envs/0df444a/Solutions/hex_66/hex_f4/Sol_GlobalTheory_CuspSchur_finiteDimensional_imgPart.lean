-- Prove2me | solution 1 for GlobalTheory.CuspSchur.finiteDimensional_imgPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:34:10.507497+00:00
-- url     : https://prove2.me/submissions/8d1face8-1112-46b5-ab06-50d7ca8bbec4

import Mathlib
import Definitions.hex_9e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableAutomorphicSpace
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfIsBaseChange
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_eb.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalRepEndomorphismScalarSchur
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_f9.hex_a7.Thm_GlobalTheory_CapAdInv_cap_commute_rt_infGL
import Theorems.hex_3d.hex_61.Thm_GlobalTheory_CuspRep_CuspSub_exists_scalar
import Theorems.hex_39.hex_f5.Thm_GlobalTheory_CuspRep_commute_cap_finRep
import Theorems.hex_df.hex_b8.Thm_GlobalTheory_CuspRep_commute_cap_lie
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_Published_AutFinGL_type_of_map
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_e5.hex_dc.Thm_GlobalTheory_VacuumEven_exists_scalar
import Theorems.hex_14.hex_60.Thm_GlobalTheory_Whittaker_IsGeneric_of_injective
import Theorems.hex_8d.hex_ef.Thm_GlobalTheory_automorphicFormsFiniteGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.Published
open GlobalTheory GlobalTheory.CuspSchur
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspSchur
theorem _root_.solution (π : CuspSub E a) {L : Subgroup (GL (Fin a) (Af E))}
    (hL : IsOpen (L : Set (GL (Fin a) (Af E)))) {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (Kinf E a) W} (hρ : AutFin.IsContRep ρ) (w : W) :
    FiniteDimensional ℂ (imgPart π L ρ w) := by
  have hc : ∀ τ u, ∃ c : ℂ, ∀ φ ∈ π.V, cap τ u φ = c • φ := fun τ u =>
    π.exists_scalar (z := cap τ u) (Algebra.subset_adjoin ⟨τ, u, rfl⟩) fun o => by
      cases o with
      | fin k => exact commute_cap_finRep τ u k
      | cpt k => exact GlobalTheory.CapAdInv.cap_commute_rt_infGL E a τ u _
      | lie X => exact commute_cap_lie τ u X
  choose c hc using hc
  have := GlobalTheory.automorphicFormsFiniteGL E a L hL W ρ hρ c
  refine FiniteDimensional.of_injective ((π.V.subtype ∘ₗ (imgPart π L ρ w).subtype).codRestrict
    (Submodule.span ℂ (AutFinGL.forms L ρ c))
    fun v => Submodule.subset_span ⟨(π.cusp _ v.1.2).1, fun k hk => congrArg Subtype.val (v.2.1 k hk), fun g => ?_,
      fun τ u => hc τ u _ v.1.2⟩)
    fun v v' e => Subtype.ext (Subtype.ext (by have e' := congrArg Subtype.val e; exact e'))
  obtain ⟨T, hT, e⟩ := v.2.2
  have h := AutFinGL.type_of_map ρ (π.V.subtype ∘ₗ T) (fun k w => congrArg Subtype.val (hT k w)) w g
  rw [LinearMap.comp_apply, e] at h
  exact h
end GlobalTheory.CuspSchur
