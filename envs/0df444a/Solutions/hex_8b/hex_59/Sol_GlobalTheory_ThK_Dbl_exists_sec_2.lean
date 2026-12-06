-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.exists_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:16.572331+00:00
-- url     : https://prove2.me/submissions/327b7a78-eb66-4156-b35f-d74bee5b53be

import Mathlib
import Definitions.hex_67.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_DeterminantProjection
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_5b.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstIdele
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstOfGood
import Theorems.hex_d5.hex_43.Thm_GlobalTheory_ThK_Dbl_mem_UG_of
import Theorems.hex_bf.hex_b6.Thm_Formalism_IndefR_DeterminantProjection_exists_aniso
import Theorems.hex_61.hex_f8.Thm_Formalism_IndefR_DeterminantProjection_hsq_map
import Theorems.hex_7d.hex_7b.Thm_Formalism_IndefR_DeterminantProjection_proj_map
import Theorems.hex_59.hex_3c.Thm_Formalism_IndefR_DeterminantProjection_proj_unitary
import Theorems.hex_ae.hex_27.Thm_Formalism_IndefR_DeterminantProjection_sigma_hsq
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_05.hex_b4.Thm_GlobalTheory_PlaceIdem_sig_sig
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_d4.hex_93.Thm_GlobalTheory_ThK_Dbl_cA_cA
import Theorems.hex_12.hex_39.Thm_GlobalTheory_ThK_Dbl_cA_eq
import Theorems.hex_4e.hex_90.Thm_GlobalTheory_UnitaryHeckeBaseChange_cA_cA
import Theorems.hex_29.hex_26.Thm_GlobalTheory_WeilM_mem_normOne
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_60.hex_8f.Thm_P2M_Formalism_IndefR_DeterminantProjection_det_proj__f4d24e7fe785
import Theorems.hex_c6.hex_c2.Thm_P2M_Formalism_IndefR_DeterminantProjection_proj_idem__4c248bb24d62


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.IndefR.DeterminantProjection
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (hc : IsCMExt F E σ) {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ Jᵀ) (hn : 1 ≤ n) :
    ∃ S : normOne (cA σ) →* UA σ J, Continuous S ∧ (∀ z, (mat (S z)).det = (z.1 : (AE F E)ˣ)) ∧
      (∀ z : normOne (cA σ), (∃ k : E, k ≠ 0 ∧ ((z.1 : (AE F E)ˣ) : AE F E) = inclR (F := F) (AF F) k) → S z ∈ ratU σ J) ∧
      ∀ (z : normOne (cA σ)) (t : AF F), t • (((z.1 : (AE F E)ˣ) : AE F E) - 1) = 0 → t • (mat (S z) - 1) = 0 := by
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ _ _
  have : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hσ := GlobalTheory.UnitaryHeckeBaseChange.sig_sig hc
  obtain ⟨u, hu⟩ := exists_aniso (σ : E →+* E) hσ Jᵀ (fun i j => hJ.1 j i) hJ.2
  have ha := inv_mul_cancel₀ hu
  have hb : (σ : E →+* E) (hsq (σ : E →+* E) Jᵀ u)⁻¹ = (hsq (σ : E →+* E) Jᵀ u)⁻¹ := by
    rw [map_inv₀, sigma_hsq (σ : E →+* E) hσ _ fun i j => hJ.1 j i]
  generalize (hsq (σ : E →+* E) Jᵀ u)⁻¹ = b at ha hb
  let i : E →+* AE F E := inclR (F := F) (AF F)
  have hR := proj_idem' _ _ _ _ ha
  have hi : ∀ a, i ((σ : E →+* E) a) = sigR (AF F) σ (i a) := fun _ => rfl
  have hA : i b * hsq (sigR (AF F) σ) (Jᵀ.map i) (fun k => i (u k)) = 1 := by
    rw [← hsq_map i (σ : E →+* E) _ hi, ← map_mul, ha, map_one]
  have h1 := proj_unitary (sigR (AF F) σ) (GlobalTheory.UnitaryHeckeBaseChange.cA_cA hc) (Jᵀ.map i)
    (fun a b => (hi _).symm.trans (congrArg i (hJ.1 b a))) _ _ hA (by rw [← hi, hb])
  have h2 := det_proj' _ _ _ _ hA
  rw [← proj_map i (σ : E →+* E) (sigR (AF F) σ) hi] at h1 h2
  generalize proj (σ : E →+* E) Jᵀ u b = R at hR h1 h2
  have hR' : R.map i * R.map i = R.map i := by rw [← Matrix.map_mul, hR]
  have cS : Continuous (sec _ hR') := continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  refine ⟨((Units.map (sec _ hR')).comp (normOne (cA σ)).subtype).codRestrict _ fun z =>
    mem_UG_of.2 (h1 z.1 (by rw [← cA_eq, mul_comm]; exact mem_normOne.1 z.2)),
    ((Continuous.units_map _ cS).comp continuous_subtype_val).subtype_mk _, fun z => h2 _,
    fun z ⟨k, k0, hk⟩ => ⟨Units.map (sec _ hR) (Units.mk0 k k0), Units.ext (Matrix.ext fun a b => ?_)⟩, fun z t ht => ?_⟩
  · change i ((1 : Matrix _ _ E) a b + (k - 1) * R a b) =
      (1 : Matrix _ _ (AE F E)) a b + (((z.1 : (AE F E)ˣ) : AE F E) - 1) * i (R a b)
    rw [hk, map_add, map_mul, map_sub, map_one, Matrix.one_apply, Matrix.one_apply, apply_ite i, map_one, map_zero]
  · change t • (1 + (((z.1 : (AE F E)ˣ) : AE F E) - 1) • R.map i - 1) = 0
    rw [add_sub_cancel_left, ← smul_assoc, ht, zero_smul]
end GlobalTheory.ThK.Dbl
