-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatAe.isBiSimple_locRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:26:46.903726+00:00
-- url     : https://prove2.me/submissions/6233c89c-4dd3-4448-a7a6-57ebfa079c9e

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_f4.hex_7c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCT
import Definitions.hex_15.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestTail
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_72.hex_2c.Thm_GlobalTheory_CuspRep_LocSph_comm_locGL
import Theorems.hex_50.hex_57.Thm_GlobalTheory_CuspRep_LocUniq_comm_locGL
import Theorems.hex_30.hex_79.Thm_GlobalTheory_CuspRep_lie_rt_fin
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_CuspRep_pLoc_locGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.LFun.SatCompare GlobalTheory.LocGL GlobalTheory.WeylGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatAe
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
variable [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.SatAe
theorem _root_.solution (π : CuspSub E a) (w : HeightOneSpectrum (𝓞 E)) : IsBiSimple (π.locRep w) := by
  intro S h1 h2
  have comm : ∀ o : Op E a, (∀ g, act o * finRep E a (locGL E a w g) = finRep E a (locGL E a w g) * act o) →
      ∀ x ∈ S, π.op o x ∈ S := fun o ho =>
    h2 (π.op o) fun g => LinearMap.ext fun φ => Subtype.ext (LinearMap.congr_fun (ho g) φ.1)
  have hop : ∀ o : Op E a, ∀ x ∈ S, π.op o x ∈ S := by
    intro o x hx
    cases o with
    | fin k =>
      let g := Matrix.GeneralLinearGroup.map (pLoc E w) k
      have h3 := comm (.fin (k * (locGL E a w g)⁻¹)) (fun g' => by
        change finRep E a _ * _ = _ * finRep E a _
        rw [← map_mul, ← map_mul, LocSph.comm_locGL w _ (by rw [map_mul, map_inv, pLoc_locGL, mul_inv_cancel])])
        _ (h1 g x hx)
      have h4 : π.op (.fin (k * (locGL E a w g)⁻¹)) (π.locRep w g x) = π.op (.fin k) x := by
        refine Subtype.ext ?_
        change finRep E a _ (finRep E a _ x.1) = finRep E a k x.1
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
      rwa [h4] at h3
    | cpt k =>
      refine comm (.cpt k) (fun g => ?_) x hx
      have h3 := congrArg (rt E a) (infGL_comm (Unitary.toUnits k) (locGL E a w g))
      rw [map_mul, map_mul] at h3
      exact h3
    | lie X => exact comm (.lie X) (fun g => lie_rt_fin X (locGL E a w g)) x hx
  have hle : S.map π.V.subtype ≤ π.V := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  refine (π.irred _ hle ?_).imp (fun e => ?_) fun e => ?_
  · rintro o _ ⟨x, hx, rfl⟩
    exact ⟨_, hop o x hx, rfl⟩
  · exact Submodule.map_injective_of_injective (Submodule.subtype_injective _) (by rw [e, Submodule.map_bot])
  · refine Submodule.map_injective_of_injective (Submodule.subtype_injective π.V) ?_
    rw [e, Submodule.map_top, Submodule.range_subtype]
end GlobalTheory.CompanionTheory.SatAe
