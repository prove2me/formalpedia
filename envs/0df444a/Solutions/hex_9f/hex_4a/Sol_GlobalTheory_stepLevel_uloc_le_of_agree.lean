-- Prove2me | solution 1 for GlobalTheory.stepLevel_uloc_le_of_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:58:20.189353+00:00
-- url     : https://prove2.me/submissions/25a010fb-7963-49b9-b49c-65d83d8ab755

import Mathlib
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelLocalGroupEqOfAgreeOffPlaces
import Theorems.hex_9e.hex_2c.Thm_Formalism_UG_P_afsplitC_prV_ne
import Theorems.hex_da.hex_63.Thm_Formalism_UG_P_afsplitU_coe
import Theorems.hex_a2.hex_28.Thm_Formalism_UG_P_afsplitU_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ}
namespace GlobalTheory
theorem _root_.solution {bad bad' : Set (HeightOneSpectrum (𝓞 F))}
    (S : StepLevel F E σ J T f bad) (S' : StepLevel F E σ J T f bad') (Q : Set (HeightOneSpectrum (𝓞 F)))
    (hQ : ∀ x, (∀ v ∈ Q, bc (prV (E := E) v) x = 1) → x ∈ S.U → x ∈ S'.U)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ Q) : S.Uloc v ≤ S'.Uloc v := by
  intro h hh
  have hx1 : bc (prV (E := E) v) (Formalism.UG.P.afsplitU v h 1) = h := Formalism.UG.P.afsplit_right1 v h 1
  have hxw : ∀ w, w ≠ v → bc (prV (E := E) w) (Formalism.UG.P.afsplitU v h 1) = 1 := by
    intro w hw
    apply Units.ext
    rw [Formalism.UG.P.afsplit_coe_bc_prV, Formalism.UG.P.afsplitU_coe, Formalism.UG.P.afsplitC_prV_ne v w hw,
      Units.val_one, Units.val_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hxU : Formalism.UG.P.afsplitU v h 1 ∈ S.U := by
    rw [S.U_eq]
    refine ⟨Formalism.UG.P.afsplitU_mem v σ J h 1 (S.Uloc_le v hh) (one_mem _), fun w => ?_⟩
    by_cases hw : w = v
    · rw [hw, hx1]; exact hh
    · rw [hxw w hw]; exact one_mem _
  have hxQ : ∀ w ∈ Q, bc (prV (E := E) w) (Formalism.UG.P.afsplitU v h 1) = 1 :=
    fun w hw => hxw w (fun he => hv (he ▸ hw))
  have h2 := ((S'.U_eq _).mp (hQ _ hxQ hxU)).2 v
  rwa [hx1] at h2
end GlobalTheory
