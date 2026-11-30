-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.card_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:50.703443+00:00
-- url     : https://prove2.me/submissions/eec60794-b632-4d78-9be3-6e6318de068a

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
import Theorems.hex_09.hex_a3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_gUp_det
import Theorems.hex_65.hex_b3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_gUp_mem
import Theorems.hex_7a.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_apply
import Theorems.hex_d0.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_red_apply
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_63.hex_a2.Thm_Formalism_TwoAdicCyclotomicDecomposition_psi_apply
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
private theorem psi_injective_of_isUnit_det (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) :
    Function.Injective (psi (W := W) g) := by
  intro a b hab
  rw [psi_apply, psi_apply] at hab
  have hinj : Function.Injective g.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det g).mpr hg)
  funext c
  exact IsFractionRing.injective W Qq (congrFun (hinj hab) c)
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution {p : ℕ} (h : Res (p : W) F) (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det)
    (U : Submodule F (Fin n → F)) :
    Nat.card (↥(LatOf (W := W) (gUp p g) U) ⧸ Submodule.comap (LatOf (W := W) (gUp p g) U).subtype (colSpan W g)) =
      Nat.card F ^ Module.finrank F U := by
  classical
  let M : Submodule W (Fin n → W) := Submodule.comap (red F n) (U.restrictScalars W)
  have inj : Function.Injective (psi (W := W) (gUp p g)) := psi_injective_of_isUnit_det _ (gUp_det h g hg)
  let e : M ≃ₗ[W] M.map (psi (gUp p g)) := Submodule.equivMapOfInjective _ inj M
  let f : M →ₗ[W] U.restrictScalars W := (red F n).restrict (fun x hx => hx)
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    choose w hw using fun c => h.surj (u c)
    have hred : red F n w = u := funext fun c => by rw [red_apply, hw]
    refine ⟨⟨w, ?_⟩, ?_⟩
    · show red F n w ∈ U
      rw [hred]; exact hu
    · exact Subtype.ext hred
  have hQ : (LinearMap.ker f).map (e : M →ₗ[W] M.map (psi (gUp p g))) =
      Submodule.comap (M.map (psi (gUp p g))).subtype (colSpan W g) := by
    ext z
    obtain ⟨m, rfl⟩ := e.surjective z
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker, Submodule.mem_comap,
      Submodule.subtype_apply]
    have he : ((e m : M.map (psi (gUp p g))) : Fin n → Qq) = psi (gUp p g) (m : Fin n → W) := rfl
    rw [he, psi_gUp_mem h g hg]
    exact Subtype.ext_iff
  calc Nat.card (↥(LatOf (W := W) (gUp p g) U) ⧸
          Submodule.comap (LatOf (W := W) (gUp p g) U).subtype (colSpan W g))
        = Nat.card (M ⧸ LinearMap.ker f) :=
          Nat.card_congr (Submodule.Quotient.equiv _ _ e hQ).toEquiv.symm
    _ = Nat.card (U.restrictScalars W) := Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv
    _ = Nat.card U := rfl
    _ = Nat.card F ^ Module.finrank F U := Module.natCard_eq_pow_finrank
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
