-- Prove2me | solution 1 for UpperTheory.V.Af.Gk.pairZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:14:02.369425+00:00
-- url     : https://prove2.me/submissions/e1f23af2-7810-495b-8a28-5bb2e46fead6

import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Definitions.hex_87.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_PairZero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host UpperTheory.V UpperTheory.V.TR UpperTheory.V.Af.Gk
namespace UpperTheory.V.Af.Gk
theorem _root_.solution :
    UpperTheory.V.Af.Gk.PairZero := by
  intro F _ _ _ π
  have hs : ∀ g h : GlobalTheory.CuspRep.GA F 0, g = h := fun g h => Units.ext (Subsingleton.elim _ _)
  let e : π.V →ₗ[ℂ] ℂ := (LinearMap.proj 1) ∘ₗ (Sm F 0).subtype ∘ₗ π.V.subtype
  have he : ∀ φ, e φ = φ.1.1 1 := fun _ => rfl
  have hinj : ∀ φ, e φ = 0 → φ = 0 := fun φ h =>
    Subtype.ext <| Subtype.ext <| funext fun g => by rw [hs g 1]; exact h
  have hfin : ∀ k φ, e (π.op (.fin k) φ) = e φ := fun k φ => congrArg φ.1.1 (hs _ _)
  have hcpt : ∀ k φ, e (π.op (.cpt k) φ) = e φ := fun k φ => congrArg φ.1.1 (hs _ _)
  have hlie : ∀ X φ, e (π.op (.lie X) φ) = 0 := fun X φ => by
    rw [Subsingleton.elim X 0]
    exact map_zero (fderiv ℝ (chart φ.1.1 1) (oneL F 0))
  refine ⟨(LinearMap.mul ℂ ℂ).compl₁₂ e e, fun φ h => hinj φ (mul_self_eq_zero.1 (h φ)),
    fun φ h => hinj φ (mul_self_eq_zero.1 (h φ)), fun k φ ψ => ?_, fun k φ ψ => ?_, fun X φ ψ => ?_⟩
  · change e _ * e _ = e φ * e ψ
    rw [hfin, hfin]
  · change e _ * e _ = e φ * e ψ
    rw [hcpt, hcpt]
  · change e _ * e _ + e _ * e _ = 0
    rw [hlie, hlie, zero_mul, mul_zero, add_zero]
end UpperTheory.V.Af.Gk
